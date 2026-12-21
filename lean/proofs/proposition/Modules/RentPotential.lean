import Mathlib

namespace RentPotential

noncomputable def g (a : ℝ) (j : ℕ) : ℝ := a * (j : ℝ) * ((j : ℝ) + 1) / 2

noncomputable def rent (a e : ℝ) (j : ℕ) : ℝ := g a j + (j : ℝ) * e

noncomputable def v (K a f e : ℝ) (j : ℕ) : ℝ :=
  K + rent a e j - (j : ℝ) * f

theorem rent_nonneg {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (j : ℕ) :
    0 ≤ rent a e j := by
  unfold rent g
  positivity

theorem rent_succ (a e : ℝ) (j : ℕ) :
    rent a e (j+1) = rent a (e+a) j + e+a := by
  simp only [rent, g, Nat.cast_add, Nat.cast_one]
  ring

theorem rent_succ_last (a e : ℝ) (j : ℕ) :
    rent a e (j+1) = rent a e j + e + ((j : ℝ)+1)*a := by
  simp only [rent, g, Nat.cast_add, Nat.cast_one]
  ring

theorem v_succ (K a f e : ℝ) (j : ℕ) :
    v K a f e (j+1) = v K a f (e+a) j + (e+a-f) := by
  simp only [v, rent_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem exists_crossing {K a e A : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hA : A < K) :
    ∃ j : ℕ, K ≤ A + rent a e j := by
  obtain ⟨j, hj⟩ := exists_nat_gt ((K-A)/a)
  have hpos : 0 < (K-A)/a := div_pos (sub_pos.mpr hA) ha
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by
    by_contra! h
    have : j = 0 := by omega
    simp [this, not_lt.mpr hpos.le] at hj)
  have hx : K-A < (j : ℝ)*a := (div_lt_iff₀ ha).mp hj
  have hprod := mul_nonneg (mul_nonneg ha.le (show (0:ℝ) ≤ j by positivity))
    (sub_nonneg.mpr hj1)
  have hcarry : 0 ≤ (j : ℝ)*e := by positivity
  exact ⟨j, by unfold rent g; nlinarith only [hx, hprod, hcarry]⟩

structure Rate (K a : ℝ) where
  L : ℕ
  positive : 0 < L
  below : g a (L-1) < K
  reached : K ≤ g a L

noncomputable def Rate.make {K a : ℝ} (hK : 0 < K) (ha : 0 < a) : Rate K a := by
  classical
  have H := exists_crossing (K:=K) (A:=0) ha (e:=0) (by norm_num) hK
  have hit : K ≤ g a (Nat.find H) := by simpa [rent] using Nat.find_spec H
  have pos : 0 < Nat.find H := by
    by_contra! hn
    have hzero : Nat.find H = 0 := by omega
    have hb : K ≤ g a (0 : ℕ) := hzero ▸ hit
    simp [g] at hb
    linarith
  refine ⟨Nat.find H, pos, ?_, hit⟩
  have hk : Nat.find H - 1 < Nat.find H := by omega
  simpa [rent] using not_le.mp (Nat.find_min H hk)

noncomputable def Rate.average {K a : ℝ} (rate : Rate K a) : ℝ :=
  (K + g a rate.L) / (rate.L : ℝ)

theorem Rate.average_formula {K a : ℝ} (r : Rate K a) :
    r.average = K/(r.L : ℝ)+a*((r.L : ℝ)+1)/2 := by
  have hL : (r.L : ℝ) ≠ 0 := by exact_mod_cast r.positive.ne'
  unfold Rate.average g
  field_simp

theorem Rate.average_ge {K a : ℝ} (r : Rate K a) : a*(r.L : ℝ) ≤ r.average := by
  have hL : 0 < (r.L : ℝ) := by exact_mod_cast r.positive
  have hprev : ((r.L-1 : ℕ) : ℝ) = (r.L : ℝ)-1 := by
    rw [Nat.cast_sub r.positive, Nat.cast_one]
  have hb := r.below
  rw [g, hprev] at hb
  have hd : a*((r.L : ℝ)-1)/2 ≤ K/(r.L : ℝ) := (le_div_iff₀ hL).2 (by nlinarith only [hb])
  rw [r.average_formula]
  linarith only [hd]

theorem Rate.v_formula {K a : ℝ} (r : Rate K a) (e : ℝ) (j : ℕ) :
    v K a r.average e j =
      ((r.L : ℝ) - (j : ℝ)) * (K/(r.L : ℝ)-a*(j : ℝ)/2) + (j : ℝ)*e := by
  have hL : (r.L : ℝ) ≠ 0 := by exact_mod_cast r.positive.ne'
  rw [r.average_formula]
  unfold v rent g
  field_simp
  ring

theorem Rate.v_fresh {K a : ℝ} (r : Rate K a) :
    v K a r.average 0 r.L = 0 := by simp [r.v_formula]

theorem Rate.v_nonneg {K a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (r : Rate K a) (j : ℕ) : 0 ≤ v K a r.average e j := by
  have hL : 0 < (r.L : ℝ) := by exact_mod_cast r.positive
  have hcarry : 0 ≤ (j : ℝ)*e := by positivity
  rw [r.v_formula]
  rcases lt_trichotomy j r.L with h | rfl | h
  · have hj1 : (j : ℝ)+1 ≤ (r.L : ℝ) := by exact_mod_cast (show j+1 ≤ r.L by omega)
    have hj : (j : ℝ) ≤ (r.L : ℝ)-1 := by linarith only [hj1]
    have hb := r.below
    rw [g, Nat.cast_sub r.positive, Nat.cast_one] at hb
    have hm := mul_le_mul_of_nonneg_left hj ha
    have hd : a*((r.L : ℝ)-1)/2 ≤ K/(r.L : ℝ) := (le_div_iff₀ hL).2 (by nlinarith only [hb])
    exact add_nonneg (mul_nonneg (by linarith only [hj]) (by linarith only [hd, hm])) hcarry
  · simpa using hcarry
  · have hj : (r.L : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show r.L+1 ≤ j by omega)
    have hr := r.reached
    rw [g] at hr
    have hm := mul_le_mul_of_nonneg_left hj ha
    have hd : K/(r.L : ℝ) ≤ a*((r.L : ℝ)+1)/2 := (div_le_iff₀ hL).2 (by nlinarith only [hr])
    exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith only [hj])
      (by linarith only [hd, hm])) hcarry

theorem Rate.v_ge_endpoint {K a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (r : Rate K a) {j : ℕ} (hj : r.L ≤ j) :
    v K a r.average e r.L ≤ v K a r.average e j := by
  rcases eq_or_lt_of_le hj with hj | hj
  · simp [hj]
  have hj1 : (r.L : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show r.L+1 ≤ j by omega)
  have hL : 0 < (r.L : ℝ) := by exact_mod_cast r.positive
  have hr := r.reached
  rw [g] at hr
  have hd : K/(r.L : ℝ) ≤ a*((r.L : ℝ)+1)/2 := (div_le_iff₀ hL).2 (by nlinarith only [hr])
  have hm := mul_le_mul_of_nonneg_left hj1 ha
  have hcarry := mul_le_mul_of_nonneg_right (show (r.L : ℝ) ≤ j by exact_mod_cast hj.le) he
  have hprod : 0 ≤ ((r.L : ℝ) - (j : ℝ)) * (K/(r.L : ℝ)-a*(j : ℝ)/2) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith only [hj1]) (by linarith only [hd, hm])
  rw [r.v_formula, r.v_formula]
  simp only [sub_self, zero_mul, zero_add]
  linarith only [hcarry, hprod]

theorem Rate.v_crossing_bound {K a e A : ℝ} (hK : 0 < K) (ha : 0 ≤ a)
    (he : 0 ≤ e) (heA : e ≤ A) (r : Rate K a) (k j : ℕ)
    (hk : k+1 ≤ r.L) (hprev : A + rent a e k < K) :
    v K a r.average e (k+1) ≤ v K a r.average e j + K := by
  have hfK : 0 ≤ r.average := by
    have hn : 0 ≤ a*(r.L : ℝ) := by positivity
    exact hn.trans r.average_ge
  have hkR : (k : ℝ)+1 ≤ (r.L : ℝ) := by exact_mod_cast hk
  have hkf : ((k : ℝ)+1)*a ≤ r.average := by
    nlinarith only [r.average_ge, mul_le_mul_of_nonneg_right hkR ha]
  rcases lt_or_ge j (k+1) with hj | hj
  · have hjR : (j : ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
    have hrj := rent_nonneg ha he j
    have hmul := mul_nonneg (sub_nonneg.mpr hjR) hfK
    simp only [v, rent_succ_last, Nat.cast_add, Nat.cast_one]
    linarith only [hprev, heA, hkf, hrj, hmul]
  · by_cases hv : v K a r.average e (k+1) ≤ K
    · linarith only [hv, r.v_nonneg ha he j]
    have hstep : (k : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast hj
    have hpos : 0 < (k : ℝ)+1 := by positivity
    have hforward : 0 ≤ e-r.average+a*((k : ℝ)+2)/2 := by
      have hfactor : v K a r.average e (k+1) - K =
          ((k : ℝ)+1)*(e-r.average+a*((k : ℝ)+2)/2) := by
        simp only [v, rent, g, Nat.cast_add, Nat.cast_one]
        ring
      exact (pos_of_mul_pos_right (by linarith only [hv, hfactor]) hpos.le).le
    have hmono := mul_le_mul_of_nonneg_left (show (0:ℝ) ≤ j by positivity) ha
    have hnonneg : 0 ≤ e-r.average + a*((j : ℝ)+(k : ℝ)+2)/2 := by
      simp only [mul_zero] at hmono
      linarith only [hforward, hmono]
    have hfactor : v K a r.average e j - v K a r.average e (k+1) =
        ((j : ℝ)-((k : ℝ)+1))*(e-r.average+a*((j : ℝ)+(k : ℝ)+2)/2) := by
      simp only [v, rent, g, Nat.cast_add, Nat.cast_one]
      ring
    linarith only [hK, hfactor, mul_nonneg (sub_nonneg.mpr hstep) hnonneg]

theorem Rate.v_le_bound {K a f e limit : ℝ} (ha : 0 ≤ a) {j k : ℕ}
    (hk : 0 < k) (hjk : j ≤ k) (h₀ : K ≤ limit)
    (hstop : v K a f e k ≤ limit) :
    v K a f e j ≤ limit := by
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkj : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hidentity :
      ((k : ℝ)-(j : ℝ))*K+(j : ℝ)*v K a f e k-(k : ℝ)*v K a f e j
        = a*(k : ℝ)*(j : ℝ)*((k : ℝ)-(j : ℝ))/2 := by
    unfold v rent g
    ring
  have hconvex : 0 ≤ a*(k : ℝ)*(j : ℝ)*((k : ℝ)-(j : ℝ))/2 := by positivity
  have hbound₀ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hkj)
  have hbound₁ := mul_le_mul_of_nonneg_left hstop hj0
  refine (mul_le_mul_iff_right₀ hkp).1 ?_
  linarith only [hidentity, hconvex, hbound₀, hbound₁]

end RentPotential
