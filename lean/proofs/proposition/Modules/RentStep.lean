import RentPotential

namespace RentPotential

noncomputable def Rate.w {K a : ℝ} (r : Rate K a) (e : ℝ) : ℝ :=
  ((Finset.range (r.L + 1)).image (v K a r.average e)).min'
    (by exact ⟨v K a r.average e 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩)

theorem Rate.w_mem {K a : ℝ} (r : Rate K a) (e : ℝ) :
    ∃ j : ℕ, j ≤ r.L ∧ r.w e = v K a r.average e j := by
  have h := Finset.min'_mem ((Finset.range (r.L + 1)).image (v K a r.average e))
    (by exact ⟨v K a r.average e 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩)
  obtain ⟨j, hj, hv⟩ := Finset.mem_image.mp h
  exact ⟨j, by simpa using hj, hv.symm⟩

theorem Rate.w_le {K a e : ℝ} (r : Rate K a) (ha : 0 ≤ a) (he : 0 ≤ e)
    (j : ℕ) : r.w e ≤ v K a r.average e j := by
  have h (i : ℕ) (hi : i ≤ r.L) : r.w e ≤ v K a r.average e i := by
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
  by_cases hj : j ≤ r.L
  · exact h j hj
  · exact (h r.L le_rfl).trans (r.v_ge_endpoint ha he (by omega))

theorem Rate.w_bounds {K a e : ℝ} (r : Rate K a) (ha : 0 ≤ a) (he : 0 ≤ e) :
    0 ≤ r.w e ∧ r.w e ≤ K := by
  obtain ⟨j, _, hj⟩ := r.w_mem e
  refine ⟨hj ▸ r.v_nonneg ha he j, ?_⟩
  simpa [v, rent, g] using r.w_le ha he 0

theorem Rate.w_zero {K a : ℝ} (r : Rate K a) (ha : 0 ≤ a) :
    r.w 0 = 0 := by
  have lower := (r.w_bounds ha (by norm_num : 0 ≤ (0 : ℝ))).1
  have upper := r.w_le ha (by norm_num : 0 ≤ (0 : ℝ)) r.L
  rw [r.v_fresh] at upper
  exact le_antisymm upper lower

theorem Rate.w_mono {K a e o : ℝ} (r : Rate K a) (ha : 0 ≤ a)
    (he : 0 ≤ e) (heo : e ≤ o) : r.w e ≤ r.w o := by
  obtain ⟨j, _, hj⟩ := r.w_mem o
  rw [hj]
  exact (r.w_le ha he j).trans (by
    unfold v rent
    linarith only [mul_le_mul_of_nonneg_left heo (show 0 ≤ (j:ℝ) by positivity)])

theorem Rate.w_step {K a o : ℝ} (r : Rate K a) (ha : 0 ≤ a)
    (ho : 0 ≤ o) (reset : Bool) :
    r.w o - r.w (if reset then 0 else o+a) ≤ o+a+(if reset then K else 0)-r.average := by
  cases reset
  · obtain ⟨j, _, hj⟩ := r.w_mem (o+a)
    have h := r.w_le ha ho (j+1)
    rw [v_succ, ← hj] at h
    simp
    linarith only [h]
  · have h := r.w_le ha ho 1
    rw [show (1:ℕ) = 0+1 by rfl, v_succ] at h
    simp [r.w_zero ha, v, rent, g] at h ⊢
    linarith only [h]

theorem rent_mono {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) :
    Monotone (rent a e) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [rent_succ_last]
  have hs : 0 ≤ ((j:ℝ)+1)*a := by positivity
  linarith only [he, hs]

def RangeMember (K a threshold e A : ℝ) (j : ℕ) : Prop :=
  A + rent a e j < K ∧ threshold ≤ A + rent a e (j+1)

noncomputable def Rate.candidates {K a : ℝ} (r : Rate K a) (threshold e A : ℝ) : Finset ℕ :=
  open scoped Classical in
  (Finset.range r.L).filter (RangeMember K a threshold e A)

theorem Rate.mem_candidates {K a threshold e A : ℝ} (r : Rate K a)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hA : 0 ≤ A) (j : ℕ) :
    j ∈ r.candidates threshold e A ↔ RangeMember K a threshold e A j := by
  classical
  simp only [Rate.candidates, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra! hj
  have hmono := rent_mono ha he hj
  have hcarry : 0 ≤ (r.L : ℝ)*e := by positivity
  have hhit := r.reached
  have hlt := h.1
  unfold rent at hmono hlt
  linarith only [hlt, hA, hmono, hcarry, hhit]

theorem Rate.candidates_nonempty {K a threshold e A : ℝ} (r : Rate K a)
    (ha : 0 < a) (he : 0 ≤ e) (hA0 : 0 ≤ A) (hAK : A < K)
    (hθ : threshold ≤ K) : (r.candidates threshold e A).Nonempty := by
  classical
  have H := exists_crossing ha he hAK
  have hpos : 0 < Nat.find H := by
    by_contra! h
    have hzero : Nat.find H = 0 := by omega
    have hb : K ≤ A + rent a e 0 := hzero ▸ Nat.find_spec H
    simp [rent, g] at hb
    linarith only [hb, hAK]
  have hprev := not_le.mp (Nat.find_min H (show Nat.find H - 1 < Nat.find H by omega))
  have hhit := Nat.find_spec H
  refine ⟨Nat.find H - 1, (r.mem_candidates ha.le he hA0 _).2 ⟨hprev, ?_⟩⟩
  rw [show Nat.find H - 1 + 1 = Nat.find H by omega]
  exact hθ.trans hhit

noncomputable def Rate.d {K a : ℝ} (r : Rate K a) (threshold e A : ℝ) : ℝ :=
  open scoped Classical in
  let values := (r.candidates threshold e A).image (fun j => v K a r.average e (j+1))
  if h : values.Nonempty then values.max' h else 0

theorem Rate.d_le_of_all {K a threshold e A upper : ℝ} (r : Rate K a)
    (hN : (r.candidates threshold e A).Nonempty)
    (h : ∀ j ∈ r.candidates threshold e A, v K a r.average e (j+1) ≤ upper) :
    r.d threshold e A ≤ upper := by
  classical
  unfold Rate.d
  dsimp only
  rw [dite_eq_left (hN.image _)]
  refine (Finset.max'_le_iff _ _).2 ?_
  intro val hm
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
  exact h j hj

theorem Rate.le_d_of_mem {K a threshold e A : ℝ} (r : Rate K a) {j : ℕ}
    (h : j ∈ r.candidates threshold e A) :
    v K a r.average e (j+1) ≤ r.d threshold e A := by
  classical
  have hv : v K a r.average e (j+1) ∈
    (r.candidates threshold e A).image (fun j => v K a r.average e (j+1)) :=
      Finset.mem_image.mpr ⟨j, h, rfl⟩
  unfold Rate.d
  dsimp only
  rw [dite_eq_left ⟨_, hv⟩]
  exact Finset.le_max' _ _ hv

theorem Rate.d_mem {K a threshold e A : ℝ} (r : Rate K a)
    (hN : (r.candidates threshold e A).Nonempty) :
    ∃ j ∈ r.candidates threshold e A, r.d threshold e A = v K a r.average e (j+1) := by
  classical
  unfold Rate.d
  dsimp only
  rw [dite_eq_left (hN.image _)]
  have h := Finset.max'_mem _ (hN.image (fun j => v K a r.average e (j+1)))
  obtain ⟨j, hj, hv⟩ := Finset.mem_image.mp h
  exact ⟨j, hj, hv.symm⟩

theorem Rate.d_bounds {K a threshold e A : ℝ} (hK : 0 < K) (ha : 0 < a)
    (he : 0 ≤ e) (heA : e ≤ A) (hAK : A < K) (hθ : threshold ≤ K)
    (r : Rate K a) :
    r.w e ≤ r.d threshold e A ∧ r.d threshold e A ≤ r.w e + K := by
  classical
  have hA := he.trans heA
  have hN := r.candidates_nonempty ha he hA hAK hθ
  obtain ⟨j, hj⟩ := show ∃ j, j ∈ r.candidates threshold e A from hN
  refine ⟨(r.w_le ha.le he (j+1)).trans (r.le_d_of_mem hj), ?_⟩
  have H := exists_crossing ha he hAK
  have hhit := Nat.find_spec H
  have hpos : 0 < Nat.find H := by
    by_contra! h
    have hz : Nat.find H = 0 := by omega
    have hzero : K ≤ A + rent a e 0 := hz ▸ hhit
    simp [rent, g] at hzero
    linarith only [hzero, hAK]
  have hpred : Nat.find H - 1 + 1 = Nat.find H := by omega
  have hp := not_le.mp (Nat.find_min H (show Nat.find H - 1 < Nat.find H by omega))
  have hbound : Nat.find H ≤ r.L := by
    apply Nat.find_min'
    have hcarry : 0 ≤ (r.L:ℝ)*e := by positivity
    unfold rent
    linarith only [r.reached, hA, hcarry]
  obtain ⟨i, _, hwi⟩ := r.w_mem e
  have hprevBound := r.v_crossing_bound hK ha.le he heA (Nat.find H-1) i
    (by omega) hp
  rw [hpred, ← hwi] at hprevBound
  apply r.d_le_of_all hN
  intro n hn
  have hlt := ((r.mem_candidates ha.le he hA n).1 hn).1
  have hn' : n+1 ≤ Nat.find H := by
    by_contra! h
    have hmono := rent_mono ha.le he (show Nat.find H ≤ n by omega)
    linarith only [hlt, hmono, hhit]
  exact Rate.v_le_bound ha.le hpos hn' (by linarith only [(r.w_bounds ha.le he).1]) hprevBound

theorem Rate.u_zero {K a threshold : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hθ : threshold ≤ K) (r : Rate K a) : max (r.d threshold 0 0-(K-threshold)) 0 = 0 := by
  apply max_eq_right
  have zero : (0:ℝ) ≤ 0 := le_rfl
  have hN := r.candidates_nonempty ha zero zero hK hθ
  have h : r.d threshold 0 0 ≤ K-threshold := by
    apply r.d_le_of_all hN
    intro j hj
    have hjL : j < r.L := by
      classical
      rw [Rate.candidates, Finset.mem_filter, Finset.mem_range] at hj
      exact hj.1
    have hθj := ((r.mem_candidates ha.le zero zero j).1 hj).2
    simp [rent] at hθj
    rcases eq_or_lt_of_le (show j+1 ≤ r.L by omega) with h | h
    · rw [h, r.v_fresh]
      linarith only [hθ]
    · have hR : ((j:ℝ)+1)+1 ≤ (r.L:ℝ) := by exact_mod_cast (show j+1+1 ≤ r.L by omega)
      have hmul := mul_le_mul_of_nonneg_left hR ha.le
      have hjpos : 0 ≤ (j:ℝ)+1 := by positivity
      have hge : a*((j:ℝ)+1+1) ≤ r.average := by linarith only [hmul, r.average_ge]
      have hg : 2*g a (j+1) ≤ ((j:ℝ)+1)*r.average := by
        simp only [g, Nat.cast_add, Nat.cast_one]
        nlinarith only [mul_le_mul_of_nonneg_left hge hjpos]
      simp only [v, rent, mul_zero, add_zero, Nat.cast_add, Nat.cast_one] at hg ⊢
      linarith only [hθj, hg]
  linarith only [h]

theorem Rate.u_step {K a threshold e A : ℝ} (hK : 0 < K) (ha : 0 < a)
    (he : 0 ≤ e) (heA : e ≤ A) (hAK : A < K)
    (hθ0 : 0 < threshold) (hθ : threshold ≤ K) (r : Rate K a) (reset : Bool)
    (hreset : reset = true → threshold ≤ A+e+a)
    (hkeep : reset = false → A+e+a < K) :
    e+a+(if reset then threshold else 0)-r.average ≤
      max (r.d threshold e A-(K-threshold)) 0 -
      max (r.d threshold (if reset then 0 else e+a)
        (if reset then 0 else A+(e+a))-(K-threshold)) 0 := by
  have hA := he.trans heA
  cases reset
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hnext := hkeep rfl
    have he' : 0 ≤ e+a := by positivity
    have hA' : 0 ≤ A+(e+a) := add_nonneg hA he'
    have hlt : A+(e+a) < K := by linarith only [hnext]
    have hN := r.candidates_nonempty ha he' hA' hlt hθ
    obtain ⟨j, hj, hd⟩ := r.d_mem hN
    obtain ⟨hj₀, hj₁⟩ := (r.mem_candidates ha.le he' hA' j).1 hj
    have hj' : j+1 ∈ r.candidates threshold e A :=
      (r.mem_candidates ha.le he hA (j+1)).2 ⟨
        by rw [rent_succ]; linarith only [hj₀],
        by rw [rent_succ]; linarith only [hj₁]⟩
    have hV := r.le_d_of_mem hj'
    rw [v_succ, ← hd] at hV
    by_cases hd' : K-threshold ≤ r.d threshold (e+a) (A+(e+a))
    · rw [max_eq_left (sub_nonneg.mpr hd')]
      linarith only [hV, le_max_left (r.d threshold e A-(K-threshold)) (0:ℝ)]
    · have hsmall : r.d threshold (e+a) (A+(e+a))-(K-threshold) ≤ 0 := by linarith only [hd']
      rw [max_eq_right hsmall, sub_zero]
      have hex : e+a-r.average ≤ 0 := by
        by_contra! hx
        have hg : 0 ≤ g a (j+1) := by unfold g; positivity
        have hm := mul_nonneg (show 0 ≤ ((j+1 : ℕ) : ℝ) by positivity) hx.le
        have hge : K ≤ v K a r.average (e+a) (j+1) := by
          unfold v rent
          nlinarith only [hg, hm]
        linarith only [hd', hd, hge, hθ0]
      exact hex.trans (le_max_right _ _)
  · simp only [↓reduceIte]
    rw [r.u_zero hK ha hθ, sub_zero]
    have hh : RangeMember K a threshold e A 0 := by
      constructor
      · simpa [rent, g] using hAK
      · have h := hreset rfl
        simp [rent, g]
        linarith only [h]
    have hD := r.le_d_of_mem ((r.mem_candidates ha.le he hA 0).2 hh)
    simp [v, rent, g] at hD
    linarith only [hD, le_max_left (r.d threshold e A-(K-threshold)) (0:ℝ)]

end RentPotential
