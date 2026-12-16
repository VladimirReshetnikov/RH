import IPRADerivations.Algebra.DividedPowers.SepticScalarRoot
import IPRADerivations.Algebra.DividedPowers.SepticZeta
import IPRADerivations.Algebra.FiniteSeries.PrimeSquareVanishing
import IPRADerivations.DiophantineNumberTheory.FermatTwoSquares

/-! # A square root of one in the algebra of `x⁴ = 63` is `±1`

Modulo a prime `p ≡ 1 (mod 4)` without a root of `x² + 7`, let `b` be fixed by
the unit with `b² = 1` in the algebra of `X⁴ = 63`. Write `b = Σ b_i·X^i`
(`monic_eval_self`). Then `b = b^p = Σ b_i·(ζ·X)^i = Σ (b_i·ζ^i)·X^i` with
`ζ = 63^((p−1)/4)` (`square_one_frobenius`, `packed_eval_frobenius`,
`generator_frobenius`), so `b_i·ζ^i ≡ b_i` for every coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Primes (prime)
open Coefficients MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

def coordTwistBody : PTm 2 := entry (sndT (var 1)) (var 0) * pw (fstT (var 1)) (var 0)

/-- The coordinates `b_i·z^i`. -/
def twistVector (F z b : PTm n) : PTm n := sequence coordTwistBody F (pairT z b)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst twistVector [subst_sequence,subst_pairT]

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
theorem twist_at (F z b l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (twistVector F z b) l ≐ entry b l * pw z l := by
  refine (sequence_decode coordTwistBody hl).eqTrans ?_
  ipra_eval [coordTwistBody,subst_entry]

/-- Evaluation at a scaled generator twists the coordinates. -/
theorem packed_eval_twist (q F R S X K z b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] packedEval q F R S (coeffScale q F z (coeffPower q F R S X one)) K b ≐
      packedEval q F R S X K (twistVector K z b) := by
  have pos := le_trans Common.one_le_two hq
  unfold packedEval
  refine fold_congr packedEvalTerm packedEvalTerm _ _ _ _ _ ?_
  ipra_enter [hj] with [hq,hF,hR,pos] using [subst_crossData,subst_coeffScale,subst_coeffPower,
    subst_twistVector,pw]
  ipra_scope j sh Δ shifting [q,F,R,S,X,K,z,b]
  refine (monic_eval_term _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (monic_eval_term _ _ _ _ _ _ _).eqSymm)
  refine (scalar_right_congr _ _ _ (coeff_power_scaled _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  have pw1 : Δ ⊢[PRAAx] coeffPower q' F' R' S' (coeffPower q' F' R' S' X' one) j ≐ coeffPower q' F' R' S' X' j :=
    (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (coeff_power_congr _ _ _ _ (.eqRefl _) (one_mul j))
  refine (scalar_right_congr _ _ _ pw1).eqTrans ?_
  have tw := twist_at K' z' b' j hj
  ipra_rw [tw] using [subst_coeffScale]

#print axioms twist_at
#print axioms packed_eval_twist

/-- The split `p = 4j + 1`. -/
theorem quarter_split (p : PTm n) (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) :
    Γ ⊢[PRAAx] p ≐ num 4 * quo p (num 4) + one :=
  (div_mod_at (x := p) (c := num 3) (.eqRefl _)).andE₁.eqTrans (congrAdd (.eqRefl _) mod4)

/-- Every coordinate of a square root of one is fixed by the twist `ζ^i`. -/
theorem septic_root_coordinates (p b l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one)
    (fix : Γ ⊢[PRAAx] coeffMul p (num 4) (weightedRoot p (num 63) one) zero
      (coeffUnit p (num 4) (weightedRoot p (num 63) one) zero) b ≐ b)
    (sq : Γ ⊢[PRAAx] coeffMul p (num 4) (weightedRoot p (num 63) one) zero
      (coeffUnit p (num 4) (weightedRoot p (num 63) one) zero)
      (coeffMul p (num 4) (weightedRoot p (num 63) one) zero b b) ≐
        coeffUnit p (num 4) (weightedRoot p (num 63) one) zero)
    (hl : Γ ⊢[PRAAx] lt l (num 4)) :
    Γ ⊢[PRAAx] rem (entry b l * pw (pw (num 63) (quo p (num 4))) l) p ≐ rem (entry b l) p := by
  let F : PTm n := num 4
  let W := weightedRoot p (num 63) one
  let X := basis p F one
  let j := quo p (num 4)
  let ζ := pw (num 63) j
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hF : Γ ⊢[PRAAx] le one F := num_le (a := 1) (b := 4) (by decide)
  have hF2 : Γ ⊢[PRAAx] le two F := num_le (a := 2) (b := 4) (by decide)
  have hW : Γ ⊢[PRAAx] lt W (pw p F) := weighted_root_lt p (num 63) F one pos hF
  have split := quarter_split p mod4
  have e4 : Γ ⊢[PRAAx] two * two ≐ num 4 := by ipra_ring
  have hodd : Γ ⊢[PRAAx] par p ≐ one :=
    (LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares.mod4_parities
      ((congrAp2 remF (.eqRefl p) e4).eqTrans mod4)).andE₁
  have bself : Γ ⊢[PRAAx] packedEval p F W zero X F b ≐ b :=
    (monic_eval_self p F W zero b h2 hF2 hW).eqTrans (scale_one_of_fixed p F W zero b pos fix)
  have frob := square_one_frobenius p F W zero b hp hF hW hodd fix sq
  have gen := generator_frobenius p j h2 split
  have atX : Γ ⊢[PRAAx] packedEval p F W zero (coeffPower p F W zero X p) F b ≐
      packedEval p F W zero (coeffScale p F ζ (coeffPower p F W zero X one)) F b := by
    ipra_rw [gen] using [subst_packedEval]
  have chain : Γ ⊢[PRAAx] coeffScale p F one (twistVector F ζ b) ≐ coeffScale p F one b :=
    (monic_eval_self p F W zero _ h2 hF2 hW).eqSymm.eqTrans
      ((packed_eval_twist p F W zero X F ζ b h2 hF hW).eqSymm.eqTrans
        (atX.eqSymm.eqTrans ((packed_eval_frobenius p F W zero X F b hp hF hW).eqSymm.eqTrans
          ((coeff_power_congr _ _ _ _ bself (.eqRefl _)).eqTrans
            (frob.eqTrans (scale_one_of_fixed p F W zero b pos fix).eqSymm)))))
  rw [CoordinateCoefficients.coordinate_scale, CoordinateCoefficients.coordinate_scale] at chain
  have e := (scalar_vector_at _ _ _ _ _ hl).eqSymm.eqTrans ((entry_congr chain (.eqRefl l)).eqTrans
    (scalar_vector_at _ _ _ _ _ hl))
  exact (congrAp2 remF ((twist_at F ζ b l hl).eqSymm.eqTrans (one_mul _).eqSymm) (.eqRefl _)).eqTrans
    (e.eqTrans (congrAp2 remF (one_mul _) (.eqRefl _)))

#print axioms quarter_split
#print axioms septic_root_coordinates

section Scalar
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (septic_zeta_square twist_fixed_zero)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)

/-- A number `p ≥ 2` with `p ≡ 1 (mod 4)` exceeds `3`. -/
theorem quarter_big (p : PTm n) (h2 : Γ ⊢[PRAAx] le two p) (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) :
    Γ ⊢[PRAAx] lt (num 3) p := by
  have split := quarter_split p mod4
  refine .orE (zero_or_succ (quo p (num 4))) ?_ ?_
  · let Δ := (quo p (num 4) ≐ zero) :: Γ
    have e : Δ ⊢[PRAAx] num 4 * quo p (num 4) + one ≐ num 4 * zero + one :=
      congrAdd (congrMul (.eqRefl _) Prf.hyp0) (.eqRefl _)
    have e' : Δ ⊢[PRAAx] num 4 * zero + one ≐ one := by ipra_ring
    have p1 : Δ ⊢[PRAAx] p ≐ one := split.wk.eqTrans (e.eqTrans e')
    exact le_lt_absurd _ h2.wk (lt_congr p1.eqSymm (.eqRefl _) (num_lt (a := 1) (b := 2) (by decide)))
  · let Δ := (quo p (num 4) ≐ succ (pred (quo p (num 4)))) :: Γ
    have e : Δ ⊢[PRAAx] num 4 * quo p (num 4) + one ≐ num 4 * succ (pred (quo p (num 4))) + one :=
      congrAdd (congrMul (.eqRefl _) Prf.hyp0) (.eqRefl _)
    have r : Δ ⊢[PRAAx] num 4 * succ (pred (quo p (num 4))) + one ≐
        num 4 + (num 4 * pred (quo p (num 4)) + one) := by
      apply deriveNat; ipra_simps; ring
    have l : Δ ⊢[PRAAx] lt (num 3) (num 4 * succ (pred (quo p (num 4))) + one) :=
      le_congr (.eqRefl _) r.eqSymm (le_add_right (num 4) _)
    exact lt_congr (.eqRefl _) (split.wk.eqTrans e).eqSymm l

/-- The coordinates `1, 2, 3` of a square root of one vanish. -/
theorem septic_root_coordinate_zero (p b l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (miss : Γ ⊢[PRAAx] noRoot p (num 7))
    (fix : Γ ⊢[PRAAx] coeffMul p (num 4) (weightedRoot p (num 63) one) zero
      (coeffUnit p (num 4) (weightedRoot p (num 63) one) zero) b ≐ b)
    (sq : Γ ⊢[PRAAx] coeffMul p (num 4) (weightedRoot p (num 63) one) zero
      (coeffUnit p (num 4) (weightedRoot p (num 63) one) zero)
      (coeffMul p (num 4) (weightedRoot p (num 63) one) zero b b) ≐
        coeffUnit p (num 4) (weightedRoot p (num 63) one) zero)
    (hl1 : Γ ⊢[PRAAx] le one l) (hl4 : Γ ⊢[PRAAx] lt l (num 4)) :
    Γ ⊢[PRAAx] dvd p (entry b l) := by
  have big := quarter_big p hp.andE₁ mod4
  have e4 : Γ ⊢[PRAAx] two * two ≐ num 4 := by ipra_ring
  have hodd : Γ ⊢[PRAAx] par p ≐ one :=
    (LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares.mod4_parities
      ((congrAp2 remF (.eqRefl p) e4).eqTrans mod4)).andE₁
  have hz2 := septic_zeta_square p (quo p (num 4)) hp hodd miss big (quarter_split p mod4)
  exact twist_fixed_zero p _ (entry b l) l hp big hz2 hl1 hl4
    (septic_root_coordinates p b l hp mod4 fix sq hl4)

end Scalar

#print axioms quarter_big
#print axioms septic_root_coordinate_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
