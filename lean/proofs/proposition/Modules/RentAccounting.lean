import RentStep

namespace RentPotential

noncomputable def Rate.z {K a : ℝ} (r : Rate K a) (θ e A o : ℝ) : ℝ :=
  max (r.d θ e A-(K-θ)) 0 - r.w o

theorem Rate.z_lower {K a θ e A o : ℝ} (r : Rate K a)
    (ha : 0 ≤ a) (ho : 0 ≤ o) :
    -K ≤ r.z θ e A o := by
  unfold Rate.z
  linarith only [(r.w_bounds ha ho).2, le_max_right (r.d θ e A-(K-θ)) (0:ℝ)]

theorem Rate.z_zero {K a θ : ℝ} (r : Rate K a)
    (hK : 0 < K) (ha : 0 < a) (hθ : θ ≤ K) :
    r.z θ 0 0 0 = 0 := by
  simp only [Rate.z, r.u_zero hK ha hθ, r.w_zero ha.le, sub_zero]

theorem Rate.z_change {K a b θ e A o : ℝ} (ra : Rate K a) (rb : Rate K b)
    (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 ≤ θ) (hθ : θ ≤ K)
    (he : 0 ≤ e) (heA : e ≤ A) (hAK : A < K) (ho : 0 ≤ o) :
    rb.z θ e A o - ra.z θ e A o ≤ 2*K := by
  have bda := ra.d_bounds hK ha he heA hAK hθ
  have bdb := rb.d_bounds hK hb he heA hAK hθ
  have bwa := ra.w_bounds ha.le ho
  have bwb := rb.w_bounds hb.le ho
  unfold Rate.z
  by_cases h : e ≤ o
  · have hhigh : max (rb.d θ e A-(K-θ)) 0 ≤ rb.w o+K := by
      apply max_le
      · linarith only [bdb.2, rb.w_mono hb.le he h, hθ]
      · linarith only [hK, bwb.1]
    linarith only [hhigh, bwa.2, le_max_right (ra.d θ e A-(K-θ)) (0:ℝ)]
  · have h' : o ≤ e := (lt_of_not_ge h).le
    have hl := ra.w_mono ha.le ho h'
    have hhigh : max (rb.d θ e A-(K-θ)) 0 ≤ rb.w o+2*K-(K-θ) := by
      apply max_le
      · linarith only [bdb.2, (rb.w_bounds hb.le he).2, bwb.1]
      · linarith only [hK, bwb.1, hθ0]
    linarith only [hhigh, hl, bda.1, le_max_left (ra.d θ e A-(K-θ)) (0:ℝ)]

theorem Rate.z_step {K a θ e A o : ℝ} (r : Rate K a)
    (hK : 0 < K) (ha : 0 < a) (hθ0 : 0 < θ) (hθ : θ ≤ K)
    (he : 0 ≤ e) (heA : e ≤ A) (hAK : A < K) (ho : 0 ≤ o)
    (s c : Bool) (hs : s = true → θ ≤ A+e+a)
    (hn : s = false → A+e+a < K) :
    (e+a+(if s then θ else 0)) - (o+a+(if c then K else 0)) ≤
      r.z θ e A o - r.z θ (if s then 0 else e+a)
        (if s then 0 else A+(e+a)) (if c then 0 else o+a) := by
  have hU := r.u_step hK ha he heA hAK hθ0 hθ s hs hn
  have hW := r.w_step ha.le ho c
  unfold Rate.z
  linarith only [hU, hW]

end RentPotential
