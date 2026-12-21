import RentAccounting

namespace RentPotential

structure Carry where
  e : ℝ
  A : ℝ

def Carry.zero : Carry := ⟨0,0⟩

def Carry.advance (s : Carry) (a : ℝ) (reset : Bool) : Carry :=
  if reset then Carry.zero else ⟨s.e+a, s.A+(s.e+a)⟩

def Carry.Test (s : Carry) (a : ℝ) : ℝ := s.A+(s.e+a)

noncomputable def Carry.reset (s : Carry) (K a : ℝ) : Bool :=
  decide (K ≤ s.Test a)

def Carry.cost (s : Carry) (K a : ℝ) (reset : Bool) : ℝ :=
  s.e+a + (if reset then K else 0)

def compareAdvance (carry a : ℝ) (reset : Bool) : ℝ :=
  if reset then 0 else carry+a

def compareCost (carry K a : ℝ) (reset : Bool) : ℝ :=
  carry+a + (if reset then K else 0)

def Relation (K scale : ℝ) (ref actual : Carry) (oRef oActual : ℝ) : Prop :=
  0 ≤ ref.e ∧ ref.e ≤ ref.A ∧ ref.A < K ∧
  ref.e ≤ actual.e ∧ actual.e ≤ scale*ref.e ∧
  ref.A ≤ actual.A ∧ actual.A ≤ scale*ref.A ∧
  0 ≤ oRef ∧ oRef ≤ oActual

theorem relation_initial {K scale : ℝ} (hK : 0 < K) :
    Relation K scale Carry.zero Carry.zero 0 0 := by
  simp [Relation, Carry.zero, hK]

theorem relation_advance {K scale a x oRef oActual : ℝ} {ref actual : Carry}
    (hK : 0 < K) (ha : 0 < a) (hl : a ≤ x) (hu : x ≤ scale*a)
    (h : Relation K scale ref actual oRef oActual) (c : Bool) :
    Relation K scale (ref.advance a (actual.reset K x)) (actual.advance x (actual.reset K x))
      (compareAdvance oRef a c) (compareAdvance oActual x c) := by
  rcases h with ⟨he, hA, _, hlE, huE, hlA, huA, ho, hoA⟩
  have hCmp₀ : 0 ≤ compareAdvance oRef a c := by cases c <;> simp [compareAdvance]; linarith only [ho, ha]
  have hCmp₁ : compareAdvance oRef a c ≤ compareAdvance oActual x c := by
    cases c <;> simp [compareAdvance]; linarith only [hoA, hl]
  by_cases hr : K ≤ actual.Test x
  · simp [Carry.reset, hr, Carry.advance, Carry.zero, Relation, hK, hCmp₀, hCmp₁]
  · have htest := lt_of_not_ge hr
    unfold Carry.Test at htest
    simp [Carry.reset, hr, Carry.advance, Relation, hCmp₀, hCmp₁]
    refine ⟨by linarith only [he, ha], by linarith only [he, hA], ?_,
      by linarith only [hl, hlE], ?_, by linarith only [hl, hlE, hlA], ?_⟩
    · linarith only [hl, hlE, hlA, htest]
    · linarith only [hu, huE]
    · linarith only [hu, huE, huA]

theorem call_bound {K scale a x oRef oActual : ℝ} {ref actual : Carry}
    (hK : 0 < K) (hs : 1 ≤ scale) (ha : 0 < a) (hl : a ≤ x) (hu : x ≤ scale*a)
    (h : Relation K scale ref actual oRef oActual) (c : Bool) :
    actual.cost K x (actual.reset K x) - scale*compareCost oActual K x c ≤
      scale*((Rate.make hK ha).z (K/scale) ref.e ref.A oRef -
        (Rate.make hK ha).z (K/scale) (ref.advance a (actual.reset K x)).e
          (ref.advance a (actual.reset K x)).A (compareAdvance oRef a c)) := by
  rcases h with ⟨he, hA, hAK, hlE, huE, hlA, huA, ho, hoA⟩
  have hs0 : 0 < scale := by linarith only [hs]
  have hθ0 := div_pos hK hs0
  have hθ : K/scale ≤ K := (div_le_iff₀ hs0).2 (by nlinarith only [mul_nonneg hK.le (sub_nonneg.mpr hs)])
  have hsub₁ : actual.Test x ≤ scale*(ref.Test a) := by
    unfold Carry.Test
    linarith only [huA, huE, hu]
  have hsub₂ : ref.Test a ≤ actual.Test x := by
    unfold Carry.Test
    linarith only [hlA, hlE, hl]
  let r := Rate.make hK ha
  have h := r.z_step hK ha hθ0 hθ he hA hAK ho (actual.reset K x) c
    (fun hreset => by
      have hHit : K ≤ actual.Test x := of_decide_eq_true hreset
      have hh := (div_le_iff₀ hs0).2 (show K ≤ ref.Test a*scale by
        linarith only [hHit, hsub₁])
      unfold Carry.Test at hh
      linarith only [hh])
    (fun hn => by
      have hMiss : ¬ K ≤ actual.Test x := of_decide_eq_false hn
      have hh := lt_of_not_ge hMiss
      unfold Carry.Test at hh hsub₂
      linarith only [hh, hsub₂])
  have hscaled := mul_le_mul_of_nonneg_left h hs0.le
  have hcomp : compareCost oRef K a c ≤ compareCost oActual K x c := by
    unfold compareCost
    linarith only [hoA, hl]
  have hcost : actual.cost K x (actual.reset K x) ≤
      scale*(ref.cost (K/scale) a (actual.reset K x)) := by
    unfold Carry.cost
    cases actual.reset K x <;> simp
    · linarith only [hu, huE]
    · have hmul : scale*(K/scale) = K := by field_simp
      linarith only [hu, huE, hmul]
  have hcomp' := mul_le_mul_of_nonneg_left hcomp hs0.le
  cases hreset : actual.reset K x <;>
    simp only [hreset, Carry.advance, Carry.zero, compareAdvance, Carry.cost, compareCost,
      Bool.false_eq_true, ↓reduceIte] at hscaled hcomp' hcost ⊢ <;>
    linarith only [hscaled, hcomp', hcost]

noncomputable def thresholdFrom (K : ℝ) (state : Carry) : List ℝ → ℝ
  | [] => 0
  | x :: xs =>
    let reset := state.reset K x
    state.cost K x reset + thresholdFrom K (state.advance x reset) xs

def comparatorFrom (K carry : ℝ) : List (ℝ × Bool) → ℝ
  | [] => 0
  | (x,reset) :: xs =>
    compareCost carry K x reset + comparatorFrom K (compareAdvance carry x reset) xs

noncomputable def changesFrom (prev : ℝ) : List ℝ → ℕ
  | [] => 0
  | a :: qs => (if prev = a then 0 else 1) + changesFrom a qs

end RentPotential
