import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGaussianBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTruncationGrid

/-! The actual finite Gaussian tails on the compact reciprocal
time interval have an inverse-tenth cutoff bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCompactGaussianTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open Products (fact)
open TwistThetaCandidateReadback (primeCharacter primeThetaBody)
open TwistThetaOriginalCoefficients (originalBody originalData subst_originalData)
open TwistThetaAmplitudes (unitAmplitudes amplitude_at subst_unitAmplitudes)
open TwistThetaOriginalTruncation (character_unit thetaSum)
open TwistThetaPanelVariation (prime_sample_at)
open TwistThetaRightGaussianBounds (inverse_eleventh)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem row_bound (f : PTm 2) (i N d U V M k p x z : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hM : Γ ⊢[PRAAx] le V (M*U)) (hi : Γ ⊢[PRAAx] le N (succ i))
    (hk : Γ ⊢[PRAAx] le k one)
    (amp : Γ ⊢[PRAAx] bounded (inst2 f i x) one one) :
    Γ ⊢[PRAAx] bounded (inst2 (primeThetaBody (originalBody f)) i (pairT d (originalData U V k p x z)))
      (fact (num 6)*pw M (num 11)) (pw N (num 9)*(succ i*succ i)) := by
  let a := succ i
  let T := a*U
  let D := pw N (num 9)*(a*a)
  let E := pw T (num 11)
  let C : PTm n := fact (num 6)
  have ha : Γ ⊢[PRAAx] le two a := le_trans hN hi
  have hT : Γ ⊢[PRAAx] le two T :=
    le_trans ha (le_congr (Common.mul_one_right a) (.eqRefl _) (mul_le_mul_left a hU))
  have hD : Γ ⊢[PRAAx] le one D := by
    have hN₁ := pw_one_le (le_trans Common.one_le_two hN) (num 9)
    ipra_pos with [hN₁] using [D, a]
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le (le_trans Common.one_le_two hT) (num 11)
  have arranged : Γ ⊢[PRAAx] le (D*pw U (num 11)) E := by
    have split : Γ ⊢[PRAAx] pw a (num 9)*(a*a)*pw U (num 11) ≐ E := by
      unfold E T
      ipra_pow_eq
    exact le_congr (.eqRefl _) split
      (mul_le_mul_right (pw U (num 11)) (mul_le_mul_right (a*a) (pw_le_pw (num 9) hi)))
  have comparison : Γ ⊢[PRAAx] le ((C*pw V (num 11))*D) ((C*pw M (num 11))*E) := by
    have time := pw_le_pw (num 11) hM
    have into : Γ ⊢[PRAAx] le ((C*pw V (num 11))*D) ((C*pw M (num 11))*(D*pw U (num 11))) :=
      le_congr (by ipra_ring) (by ipra_pow_eq) (mul_le_mul_right (C*D) time)
    exact le_trans into (mul_le_mul_left (C*pw M (num 11)) arranged)
  have sample := inverse_eleventh T V k z p hT hV hk
  have weight := bounded_radius_mono _ _ _ _ _ hE hD comparison sample
  have coeff := bound_congr (.eqRefl _) (one_mul one) (.eqRefl _)
    (bounded_product_one_right (le_refl one) (character_unit d a) amp)
  have product := GaussianRationalReciprocal.bounded_product_one_left hD coeff weight
  exact bound_congr (prime_sample_at f i d U V k p x z).eqSymm (one_mul _) (.eqRefl _) product

set_option maxHeartbeats 550000 in
/-- At time at least 1/M, every appended finite tail of the actual
parity-weighted theta sum has error at most 6! M^11 / N^10. -/
theorem cutoff_distance_at_parity (f : PTm 2) (N L d U V M k p x z : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hM : Γ ⊢[PRAAx] le V (M*U)) (hk : Γ ⊢[PRAAx] le k one)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f (N+L) x) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f (N+L) d U V k p x z) (thetaSum f N d U V k p x z)
      (fact (num 6)*pw M (num 11)) (pw N (num 10)) := by
  let g := primeThetaBody (originalBody f)
  let y := pairT d (originalData U V k p x z)
  let D := pw N (num 9)
  let C := fact (num 6)*pw M (num 11)
  have hN₁ := le_trans Common.one_le_two hN
  have hD := pw_one_le hN₁ (num 9)
  have rows : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB g) N L C D (pairT N y) := by
    unfold scaledRowsBoundedOn
    ipra_enter [hi] with [hN, hU, hV, hM, hk, amp]
      using [C, D, y, subst_originalData, subst_unitAmplitudes, fact, pw, subst_ap1, subst_ap2, PTm.subst_num]
    ipra_scope i sh Δ
    let j := sh N+i
    have live : Δ ⊢[PRAAx] lt j (sh N+sh L) :=
      le_congr (add_succ (sh N) i) (.eqRefl _) (add_le_add_left (sh N) hi)
    have inside : Δ ⊢[PRAAx] le (sh N) (succ j) := le_trans (le_add_right (sh N) i) (le_succ_self j)
    have row := row_bound f j (sh N) (sh d) (sh U) (sh V) (sh M) (sh k) (sh p) (sh x) (sh z)
      hN hU hV hM inside hk (amplitude_at f (sh N+sh L) (sh x) j amp live)
    have read := inst2_offB_pair (Γ := Δ) g i (sh N)
      (pairT (sh d) (originalData (sh U) (sh V) (sh k) (sh p) (sh x) (sh z)))
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) row
  have tail := scaled_tail_bound_on (offB g) N L C D (pairT N y) hN₁ hD rows
  have split := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) g N L y
  have read := (qsub_congr split (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (sum_canonical (offB g) L (pairT N y)))
  have product : Γ ⊢[PRAAx] D*N ≐ pw N (num 10) := by unfold D; ipra_pow_eq
  exact bound_congr read.eqSymm (.eqRefl _) product tail

set_option maxHeartbeats 550000 in
/-- On the original compact reciprocal window the conductor guard and
literal coefficient cutoff fund a uniform tail of 1/T^8. -/
theorem cutoff_on_compact_window_at_parity (f : PTm 2) (N L d U V P T k p x z : PTm n)
    (ht : Γ ⊢[PRAAx] le one T) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (conductor : Γ ⊢[PRAAx] le P (T*T))
    (start : Γ ⊢[PRAAx] le V ((num 16*P)*U))
    (cut : Γ ⊢[PRAAx] le (coefficientCutoff T) N) (hk : Γ ⊢[PRAAx] le k one)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f (N+L) x) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f (N+L) d U V k p x z) (thetaSum f N d U V k p x z)
      one (pw T (num 8)) := by
  let M := num 16*P
  let C := fact (num 6)*pw M (num 11)
  let A : PTm n := num 16384
  have hN : Γ ⊢[PRAAx] le two N := by
    have floor : Γ ⊢[PRAAx] le two (coefficientCutoff T) := by
      ipra_le! with [ht] using [coefficientCutoff]
    exact le_trans floor cut
  have hDen := pw_one_le (le_trans Common.one_le_two hN) (num 10)
  have bound := cutoff_distance_at_parity f N L d U V M k p x z hN hU hV start hk amp
  have freq : Γ ⊢[PRAAx] le M (num 16*(T*T)) := mul_le_mul_left _ conductor
  have expense : Γ ⊢[PRAAx] le (C*pw T (num 8)) ((fact (num 6)*pw (num 16) (num 11))*pw T (num 30)) := by
    have read : Γ ⊢[PRAAx] (fact (num 6)*pw (num 16*(T*T)) (num 11))*pw T (num 8) ≐
        (fact (num 6)*pw (num 16) (num 11))*pw T (num 30) := by ipra_pow_eq
    exact le_congr (.eqRefl _) read
      (mul_le_mul_right (pw T (num 8)) (mul_le_mul_left (fact (num 6)) (pw_le_pw (num 11) freq)))
  have const : Γ ⊢[PRAAx] le (fact (num 6)*pw (num 16) (num 11)) (pw A (num 10)) := by
    -- Six factorial is less than 2^10 and sixteen is 2^4.
    have hf : Γ ⊢[PRAAx] fact (num 6) ≐ num 720 := by
      ipra_rw [fact_succ (num 5) zero, fact_succ (num 4) zero, fact_succ (num 3) zero,
        fact_succ two zero, fact_succ one zero, fact_succ zero zero, fact_zero zero]
      ipra_ring
    have basis : Γ ⊢[PRAAx] le (num 720) (pw two (num 10)) :=
      le_congr (.eqRefl _) (by ipra_pow_eq) (by ipra_le! : Γ ⊢[PRAAx] le (num 720) (num 1024))
    have reading : Γ ⊢[PRAAx] num 720*pw (num 16) (num 11) ≐ num 720*pw two (num 44) := by
      ipra_pow_eq
    have bigger : Γ ⊢[PRAAx] pw two (num 10)*pw two (num 44) ≐ pw two (num 54) := by
      ipra_pow_eq
    have small : Γ ⊢[PRAAx] le (pw two (num 6)) A :=
      le_congr (by ipra_pow_eq) (.eqRefl _) (by ipra_le! using [A] : Γ ⊢[PRAAx] le (num 64) A)
    have top : Γ ⊢[PRAAx] le (pw two (num 60)) (pw A (num 10)) :=
      le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw (num 10) small)
    have lower := le_congr (reading.eqSymm.eqTrans (congrMul hf.eqSymm (.eqRefl _))) bigger
      (mul_le_mul_right (pw two (num 44)) basis)
    exact le_trans lower (le_trans (pw_le_pw_exp Common.one_le_two (by ipra_le!)) top)
  have enough : Γ ⊢[PRAAx] le (C*pw T (num 8)) (pw N (num 10)) := by
    have read : Γ ⊢[PRAAx] pw A (num 10)*pw T (num 30) ≐ pw (coefficientCutoff T) (num 10) := by
      ipra_pow_eq using [A, coefficientCutoff]
    exact le_trans expense (le_trans
      (le_congr (.eqRefl _) read (mul_le_mul_right (pw T (num 30)) const)) (pw_le_pw (num 10) cut))
  exact distance_radius_mono _ _ _ _ _ _ hDen (pw_one_le ht (num 8))
    (le_congr (.eqRefl _) (one_mul _).eqSymm enough) bound

theorem cutoff_distance (f : PTm 2) (N L d U V M p x z : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hM : Γ ⊢[PRAAx] le V (M*U)) (amp : Γ ⊢[PRAAx] unitAmplitudes f (N+L) x) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f (N+L) d U V one p x z) (thetaSum f N d U V one p x z)
      (fact (num 6)*pw M (num 11)) (pw N (num 10)) :=
  cutoff_distance_at_parity f N L d U V M one p x z hN hU hV hM (le_refl _) amp

theorem cutoff_on_compact_window (f : PTm 2) (N L d U V P T p x z : PTm n)
    (ht : Γ ⊢[PRAAx] le one T) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (conductor : Γ ⊢[PRAAx] le P (T*T))
    (start : Γ ⊢[PRAAx] le V ((num 16*P)*U))
    (cut : Γ ⊢[PRAAx] le (coefficientCutoff T) N) (amp : Γ ⊢[PRAAx] unitAmplitudes f (N+L) x) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f (N+L) d U V one p x z) (thetaSum f N d U V one p x z)
      one (pw T (num 8)) :=
  cutoff_on_compact_window_at_parity f N L d U V P T one p x z ht hU hV conductor start cut (le_refl _) amp

#print axioms cutoff_distance_at_parity
#print axioms cutoff_on_compact_window_at_parity
#print axioms cutoff_distance
#print axioms cutoff_on_compact_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCompactGaussianTail
