import Target
import RentBound

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨K, ε, q, x, firstReset, resets, hK, hε, hq, hlen, hrlen, hpos, happrox, hbad⟩
  have h := RentPotential.total_bound hK hε q x firstReset resets hq hlen hrlen hpos happrox
  apply (not_lt_of_ge ?_) hbad
  cases q with
  | nil => exact (hq rfl).elim
  | cons a q =>
    unfold RentPotential.rawThresholdStep RentPotential.rawComparatorStep RentPotential.rawCountStep at h
    simpa only [Nat.cast_one, Nat.cast_ofNat] using h
