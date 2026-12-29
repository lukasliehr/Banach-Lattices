import Lean_Code.RK.Probe
import Lean_Code.RK.Auxiliary

/-! # Simultaneous choice of the generator pairs

Every request in the schedule is specified by countable data. In addition
to the slots it carries one matrix and one row probe. The effect of each
probe on its own request will be checked when that request is used.
-/

open Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace BL.RK

open Y

structure Request where
  src : Batch Src
  dst : Batch Tgt
  M : Mat Src Tgt
  probe : Probe
  ne : ∀ b, dst.v b ∉ raw Tgt
  copy : ∀ j b, proj j (src.v b) = dst.v b ∨ proj j (src.v b) = 0
  hit : ∀ b, ∃ j, proj j (src.v b) = dst.v b

theorem Request.ne_src (r : Request) (b : Bits) : r.src.v b ∉ raw Src := by
  obtain ⟨j,hj⟩ := r.hit b
  intro h
  exact r.ne b (hj ▸ proj_raw j h)

section
open Cardinal

private theorem prod_card {C D : Type} (h : #C ≤ 𝔠) (k : #D ≤ 𝔠) :
    #(C × D) ≤ 𝔠 := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' h k).trans_eq continuum_mul_self

private theorem exp_card {C D : Type} [Countable C] (h : #D ≤ 𝔠) : #(C → D) ≤ 𝔠 := by
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right h).trans ((power_le_power_left continuum_ne_zero
    mk_le_aleph0).trans_eq continuum_power_aleph0)

private theorem c_card {C : Type} [Countable C] : #C ≤ 𝔠 :=
  mk_le_aleph0.trans aleph0_lt_continuum.le

theorem keep_card : #Keep ≤ 𝔠 := by
  let f (z : Keep) (i : Edge) := z i.1 i.2
  have hf : Function.Injective f := by
    intro x y he
    exact funext fun n => funext fun i => congrFun he ⟨n,i⟩
  exact (mk_le_of_injective hf).trans (exp_card c_card)

theorem batch_card {C : Type} [Countable C] : #(Batch C) ≤ 𝔠 := by
  let f (r : Slot C) := (r.t,r.parent,r.win,r.scores,r.keep)
  have he : Function.Injective f := by
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ h
    simp only [f,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    rfl
  exact (mk_list_le_max _).trans (max_le aleph0_lt_continuum.le
    ((mk_le_of_injective he).trans (prod_card c_card (prod_card path_card
      (prod_card (exp_card c_card) (prod_card scores_card keep_card))))))

theorem probe_card : #Probe ≤ 𝔠 := by
  let f (P : Probe) := (P.s,P.l,P.f)
  have he : Function.Injective f := by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
    simp only [f,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  exact (mk_le_of_injective he).trans (prod_card c_card
    (prod_card (exp_card c_card) (exp_card (exp_card c_card))))

theorem request_card : #Request ≤ 𝔠 := by
  let f (r : Request) := (r.src,r.dst,r.M,r.probe)
  have he : Function.Injective f := by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ h
    simp only [f,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    rfl
  exact (mk_le_of_injective he).trans
    (prod_card batch_card (prod_card batch_card (prod_card Mat.card probe_card)))

end

namespace Batch
variable {C : Type} (l : Batch C)

theorem bad_count (f : Y C →L[ℝ] ℝ) :
    {b | ¬Tendsto (fun n => f (l.actual b n)) atTop (𝓝 0)}.Countable :=
  adEx l.actual (fun b n => lift_pos (l.part_pos b n))
    (fun b _ _ h => lift_mono (l.part_anti b h)) _ l.actual_sum f

theorem bad_zero (f : Y C →L[ℝ] ℝ) (hf : ∀ x ∈ U C, f x = 0) :
    {b | f (lift (l.v b)) ≠ 0}.Countable := by
  refine (l.bad_count f).mono ?_
  intro b hb hh
  have he (n) : f (lift (l.v b)) = f (l.actual b n) := by
    have hu := hf _ (l.actual_diff b n)
    rwa [map_sub,sub_eq_zero] at hu
  exact hb (tendsto_nhds_unique tendsto_const_nhds
    (show Tendsto (fun _ : ℕ => f (lift (l.v b))) atTop (𝓝 0) from
      (show Tendsto (fun n => f (l.actual b n)) atTop (𝓝 0) from hh).congr
        (fun n => (he n).symm)))

end Batch

structure System where
  req : Rank → Request
  lab : Rank → Bits
  many : ∀ r, ¬ (lab '' {i | req i = r}).Countable
  inj : Function.Injective lab
  future : ∀ i j, i < j →
    (req i).probe.L (lab i) (lift ((req j).dst.v (lab j))) = 0
  past : ∀ i j, i < j →
    Tendsto (fun n => read ((req i).dst.v (lab i))
      ((req j).M.op ((req j).src.actual (lab j) n))) atTop (𝓝 0)

theorem system_exists (r₀ : Request) : Nonempty System := by
  let : Nonempty Request := ⟨r₀⟩
  let bad (r : Request) (b : Bits) (s : Request) :=
    {d | r.probe.L b (lift (s.dst.v d)) ≠ 0} ∪
    {d | ¬ Tendsto (fun n => read (r.dst.v b) (s.M.op (s.src.actual d n))) atTop (𝓝 0)}
  have hc (r b s) : (bad r b s).Countable :=
    (s.dst.bad_zero (r.probe.L b) (fun _ h => r.probe.zero_U b h)).union
      (s.src.bad_count ((read _).comp s.M.op))
  obtain ⟨req,lab,hm,hi,he⟩ := schedule Request request_card bad hc
  exact ⟨⟨req,lab,hm,hi,
    fun i j h => by_contra (fun hn => he i j h (.inl hn)),
    fun i j h => by_contra (fun hn => he i j h (.inr hn))⟩⟩

namespace System

variable (S : System)

def E : Family Src Rank where
  v i := (S.req i).src.v (S.lab i)
  nonneg _ := Batch.pos _ _
  tight _ := Batch.tight _ _
  singular _ := Batch.singular _ _
  ne _ := Request.ne_src _ _
  apart _ _ h := Batch.apart _ _ (S.inj.ne h)

def F : Family Tgt Rank where
  v i := (S.req i).dst.v (S.lab i)
  nonneg _ := Batch.pos _ _
  tight _ := Batch.tight _ _
  singular _ := Batch.singular _ _
  ne _ := Request.ne _ _
  apart _ _ h := Batch.apart _ _ (S.inj.ne h)

theorem proj_space (j : Fin 2) {x : Y Src} (hx : x ∈ S.E.space) : proj j x ∈ S.F.space := by
  refine S.E.induction (P := fun x => proj j x ∈ S.F.space)
    (S.F.closed.preimage (proj j).continuous) (fun _ h => S.F.U_space (proj_U _ h)) ?_
    (fun x y h k => by rw [map_add]; exact S.F.space.add_mem h k)
    (fun r x h => by rw [map_smul]; exact S.F.space.smul_mem r h) hx
  intro i
  rw [Family.gen,proj_lift]
  rcases (S.req i).copy j (S.lab i) with h|h
  · have he : proj j (S.E.v i) = S.F.v i := h
    rw [he]; exact S.F.gen_space _
  · have he : proj j (S.E.v i) = 0 := h
    rw [he,map_zero]; exact Submodule.zero_mem _

def Proj (j : Fin 2) : S.E.X →L[ℝ] S.F.X :=
  ((proj j).comp S.E.space.subtypeL).codRestrict S.F.space
    fun x => S.proj_space j x.property

@[simp] theorem Proj_val (j : Fin 2) (x : S.E.X) : (S.Proj j x).val = proj j x.val := rfl

theorem input_mem (i : Rank) (n : ℕ) :
    (S.req i).src.actual (S.lab i) n ∈ S.E.space := by
  have hh := S.E.U_space ((S.req i).src.actual_diff (S.lab i) n)
  have he : lift ((S.req i).src.v (S.lab i)) ∈ S.E.space := S.E.gen_space i
  simpa only [sub_sub_cancel] using S.E.space.sub_mem he hh

def input (i : Rank) (n : ℕ) : S.E.X :=
  ⟨(S.req i).src.actual (S.lab i) n,S.input_mem i n⟩

theorem input_pos (i : Rank) (n : ℕ) : 0 ≤ S.input i n :=
  lift_pos (Batch.part_pos _ _ _)

theorem input_le (i : Rank) (n : ℕ) : S.input i n ≤ S.input i 0 :=
  lift_mono ((S.req i).src.part_anti (S.lab i) (Nat.zero_le n))

theorem input_diff (i : Rank) (n : ℕ) : (S.input i 0 - S.input i n).val ∈ U Src := by
  change lift ((S.req i).src.part (S.lab i) 0) - (S.req i).src.actual (S.lab i) n ∈ U Src
  rw [Batch.part_zero]
  exact Batch.actual_diff _ _ _

variable {S} {T : S.E.X →L[ℝ] S.F.X} {M : Mat Src Tgt}

theorem exactOccurrence (h : S.E.Acts S.F T M) (r : Request) :
    ∃ i : Rank, S.req i = r ∧
      ∀ n : ℕ, (T (S.input i n)).val = M.op (r.src.actual (S.lab i) n) := by
  let g (q : Vertex Tgt) :=
    (ev q).comp ((S.F.space.subtypeL.comp T) - (M.op.comp S.E.space.subtypeL))
  choose f hf _ using fun q => exists_extension_norm_eq S.E.space (g q)
  have hu (q : Vertex Tgt) (x : Y Src) (hx : x ∈ U Src) : f q x = 0 := by
    let u : S.E.X := ⟨x,S.E.U_space hx⟩
    change f q u.val = 0
    rw [hf]
    change ((T u).val - M.op u.val) q = 0
    rw [h.agree u hx,sub_self,Y.zero_apply]
  have hc : (⋃ q : Vertex Tgt, {b | f q (lift (r.src.v b)) ≠ 0}).Countable :=
    countable_iUnion fun q => r.src.bad_zero _ (hu q)
  obtain ⟨b,⟨i,hi,rfl⟩,hb⟩ := Set.not_subset.mp (fun h' => S.many r (hc.mono h'))
  change S.req i = r at hi
  refine ⟨i,hi,fun n => ?_⟩
  subst r
  have he : (T (S.input i 0)).val = M.op (S.input i 0).val := by
    apply Y.ext
    intro q
    have hh : f q (lift ((S.req i).src.v (S.lab i))) = 0 :=
      by_contra (fun he' => hb (mem_iUnion.mpr ⟨q,he'⟩))
    have hh' : f q (S.input i 0).val = 0 := by
      change f q (lift ((S.req i).src.part (S.lab i) 0)) = 0
      rwa [Batch.part_zero]
    rw [hf] at hh'
    exact sub_eq_zero.mp hh'
  have he' := h.agree _ (S.input_diff i n)
  rw [map_sub,Submodule.coe_sub,Submodule.coe_sub,map_sub,he] at he'
  exact (sub_right_inj.mp he').symm

end System
end BL.RK
