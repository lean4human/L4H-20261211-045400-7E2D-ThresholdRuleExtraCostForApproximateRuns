import RentLists

namespace RentPotential

theorem boundFrom {K scale : ℝ} (hK : 0 < K) (hs : 1 ≤ scale)
    (q actual : List ℝ) (resets : List Bool)
    (hlen : actual.length = q.length) (hrlen : resets.length = actual.length)
    (hpos : ∀ a ∈ q, 0 < a)
    (happrox : ∀ entry ∈ q.zip actual, entry.1 ≤ entry.2 ∧ entry.2 ≤ scale*entry.1)
    {prev : ℝ} (hprev : 0 < prev) (sRef sActual : Carry) (oRef oActual : ℝ)
    (hrel : Relation K scale sRef sActual oRef oActual) :
    thresholdFrom K sActual actual - scale*comparatorFrom K oActual (actual.zip resets) ≤
      scale*((Rate.make hK hprev).z (K/scale) sRef.e sRef.A oRef +
        K + 2*K*(changesFrom prev q : ℝ)) := by
  have hs0 : 0 < scale := by linarith only [hs]
  have hθ0 := div_pos hK hs0
  have hθ : K/scale ≤ K := (div_le_iff₀ hs0).2
    (by nlinarith only [mul_nonneg hK.le (sub_nonneg.mpr hs)])
  induction q generalizing actual resets prev sRef sActual oRef oActual with
  | nil =>
    have hEmpty : actual = [] := List.length_eq_zero_iff.mp hlen
    subst actual
    have hz := (Rate.make hK hprev).z_lower (θ:=K/scale) (e:=sRef.e) (A:=sRef.A)
      hprev.le hrel.2.2.2.2.2.2.2.1
    have hnonneg : 0 ≤ (Rate.make hK hprev).z (K/scale) sRef.e sRef.A oRef + K := by
      linarith only [hz]
    simpa [thresholdFrom, comparatorFrom, changesFrom] using mul_nonneg hs0.le hnonneg
  | cons a q ih =>
    cases actual with
    | nil => simp at hlen
    | cons x actual =>
      cases resets with
      | nil => simp at hrlen
      | cons c resets =>
        have ha := hpos a (by simp)
        have hq := fun b hb => hpos b (List.mem_cons_of_mem _ hb)
        have hx := happrox (a,x) (by simp)
        have hrest := fun entry hb => happrox entry (by
          simp only [List.zip_cons_cons]
          exact List.mem_cons_of_mem _ hb)
        have hlen' : actual.length = q.length := by simpa using hlen
        have hrlen' : resets.length = actual.length := by simpa using hrlen
        have hstep := call_bound hK hs ha hx.1 hx.2 hrel c
        have hnext := relation_advance hK ha hx.1 hx.2 hrel c
        have htail := ih actual resets hlen' hrlen' hq hrest ha _ _ _ _ hnext
        have hchange :
            (Rate.make hK ha).z (K/scale) sRef.e sRef.A oRef -
              (Rate.make hK hprev).z (K/scale) sRef.e sRef.A oRef ≤
                (if prev = a then 0 else 2*K) := by
          split
          · next h => subst prev; simp
          · exact (Rate.make hK hprev).z_change (Rate.make hK ha)
              hK hprev ha hθ0.le hθ hrel.1 hrel.2.1 hrel.2.2.1 hrel.2.2.2.2.2.2.2.1
        have hchange' := mul_le_mul_of_nonneg_left hchange hs0.le
        simp only [List.zip_cons_cons, thresholdFrom, comparatorFrom, changesFrom, Nat.cast_add]
        split_ifs at hchange' ⊢ <;>
          simp only [Nat.cast_zero, Nat.cast_one, zero_add] at * <;>
          linarith only [hstep, htail, hchange']

noncomputable def rawThresholdStep (K : ℝ) (state : ℝ × ℝ × ℝ) (increment : ℝ) :
    ℝ × ℝ × ℝ :=
  let history := state.1 + increment
  let test := state.2.1 + history
  let cost := state.2.2 + history
  if K ≤ test then (0, 0, cost + K) else (history, test, cost)

def rawComparatorStep (K : ℝ) (state : ℝ × ℝ) (entry : ℝ × Bool) : ℝ × ℝ :=
  let history := state.1 + entry.1
  let cost := state.2 + history
  if entry.2 then (0, cost + K) else (history, cost)

theorem threshold_fold (K : ℝ) (xs : List ℝ) (e A cost : ℝ) :
    (xs.foldl (rawThresholdStep K) (e,A,cost)).2.2 = cost+thresholdFrom K ⟨e,A⟩ xs := by
  induction xs generalizing e A cost with
  | nil => simp [thresholdFrom]
  | cons x xs ih =>
    by_cases h : K ≤ A+(e+x)
    · simp only [List.foldl_cons, rawThresholdStep, h, ↓reduceIte, ih, thresholdFrom,
        Carry.reset, Carry.Test, decide_true, Carry.cost, Carry.advance, Carry.zero]
      ring
    · simp only [List.foldl_cons, rawThresholdStep, h, ↓reduceIte, ih, thresholdFrom,
        Carry.reset, Carry.Test, decide_false, Carry.cost, Carry.advance,
        Bool.false_eq_true, add_zero]
      ring

theorem comparator_fold (K : ℝ) (xs : List (ℝ × Bool)) (o cost : ℝ) :
    (xs.foldl (rawComparatorStep K) (o,cost)).2 = cost+comparatorFrom K o xs := by
  induction xs generalizing o cost with
  | nil => simp [comparatorFrom]
  | cons row xs ih =>
    rcases row with ⟨x,c⟩
    cases c <;> simp [rawComparatorStep, ih, comparatorFrom, compareCost, compareAdvance] <;> ring

noncomputable def rawCountStep (count : ℕ) (pair : ℝ × ℝ) : ℕ :=
  if pair.1 = pair.2 then count else count+1

theorem count_fold (prev : ℝ) (q : List ℝ) (count : ℕ) :
    ((prev::q).zip q).foldl rawCountStep count = count + changesFrom prev q := by
  induction q generalizing prev count with
  | nil => simp [changesFrom]
  | cons a q ih =>
    simp only [List.zip_cons_cons, List.foldl_cons, rawCountStep, ih, changesFrom]
    split <;> omega

theorem total_bound {K ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (q x : List ℝ)
    (first : Bool) (resets : List Bool) (hq : q ≠ [])
    (hlen : x.length = q.length) (hrlen : resets.length = x.length)
    (hpos : ∀ a ∈ q, 0 < a)
    (happrox : ∀ entry ∈ q.zip x, entry.1 ≤ entry.2 ∧ entry.2 ≤ (1+ε)*entry.1) :
    (x.foldl (rawThresholdStep K) (0,0,0)).2.2 ≤
      (1+ε)*(((x.zip resets).foldl (rawComparatorStep K) (0,if first then K else 0)).2
        + (2*((match q with
          | [] => (0 : ℕ)
          | a::rest => ((a::rest).zip rest).foldl rawCountStep 1 : ℕ) : ℝ) - 1)*K) := by
  rw [threshold_fold, comparator_fold]
  cases q with
  | nil => contradiction
  | cons a q =>
    have ha := hpos a (by simp)
    have hscale : 1 ≤ 1+ε := by linarith only [hε]
    have h := boundFrom hK hscale (a::q) x resets hlen hrlen hpos happrox ha
      Carry.zero Carry.zero 0 0 (relation_initial hK)
    have hθ : K/(1+ε) ≤ K := (div_le_iff₀ (by linarith only [hε])).2
      (by nlinarith only [mul_nonneg hK.le hε])
    have hz := (Rate.make hK ha).z_zero hK ha hθ
    have hfirst : 0 ≤ (if first then K else 0) := by cases first <;> simp [hK.le]
    have hscaledFirst := mul_nonneg (show 0 ≤ 1+ε by linarith only [hε]) hfirst
    simp [Carry.zero, hz, changesFrom] at h
    norm_num [count_fold]
    linarith only [h, hscaledFirst]

end RentPotential
