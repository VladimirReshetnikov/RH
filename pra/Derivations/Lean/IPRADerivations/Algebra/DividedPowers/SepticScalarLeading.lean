import IPRADerivations.Algebra.DividedPowers.SepticScalarRoot
import IPRADerivations.Algebra.DividedPowers.SepticZeta
import IPRADerivations.Algebra.FiniteSeries.PrimeSquareVanishing
import IPRADerivations.DiophantineNumberTheory.FermatTwoSquares
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection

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
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (subst_basis)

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

/-- The entry zero of `b` against the scalar `b_0·1`. -/
theorem scalar_entry_zero (p b : PTm n) (h2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (one * entry b zero) p ≐
      rem (entry b zero * entry (basis p (num 4) zero) zero) p := by
  have read := LeanProofs.IPRA.Algebra.FiniteAlgebra.basis_at p (num 4) zero zero h2
    (num_lt (a := 0) (b := 4) (by decide))
  have r1 : Γ ⊢[PRAAx] entry (basis p (num 4) zero) zero ≐ one := read.eqTrans (eqb_of_eq (.eqRefl _))
  exact congrAp2 remF ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) r1.eqSymm)) (.eqRefl _)

/-- A positive entry of `b` divisible by `p` against the scalar `b_0·1`. -/
theorem scalar_entry_pos (p b k : PTm n) (h2 : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] lt k (num 4))
    (h0 : Γ ⊢[PRAAx] lt zero k) (d : Γ ⊢[PRAAx] dvd p (entry b k)) :
    Γ ⊢[PRAAx] rem (one * entry b k) p ≐
      rem (entry b zero * entry (basis p (num 4) zero) k) p := by
  have read := LeanProofs.IPRA.Algebra.FiniteAlgebra.basis_at p (num 4) zero k h2 hk
  have r0 : Γ ⊢[PRAAx] entry (basis p (num 4) zero) k ≐ zero := read.eqTrans (eqb_zero_of_gt h0)
  have z : Γ ⊢[PRAAx] entry b zero * entry (basis p (num 4) zero) k ≐ zero :=
    (congrMul (.eqRefl _) r0).eqTrans (by ipra_ring)
  exact (congrAp2 remF (one_mul _) (.eqRefl _)).eqTrans
    (d.eqTrans ((congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero p)).eqSymm)

/-- A square root of one in the algebra of `X⁴ = 63` is the scalar `b_0`. -/
theorem septic_root_scalar (p b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (miss : Γ ⊢[PRAAx] noRoot p (num 7))
    (fix : Γ ⊢[PRAAx] coeffMul p (num 4) (weightedRoot p (num 63) one) zero
      (coeffUnit p (num 4) (weightedRoot p (num 63) one) zero) b ≐ b)
    (sq : Γ ⊢[PRAAx] coeffMul p (num 4) (weightedRoot p (num 63) one) zero
      (coeffUnit p (num 4) (weightedRoot p (num 63) one) zero)
      (coeffMul p (num 4) (weightedRoot p (num 63) one) zero b b) ≐
        coeffUnit p (num 4) (weightedRoot p (num 63) one) zero) :
    Γ ⊢[PRAAx] b ≐ coeffScalar p (num 4) (weightedRoot p (num 63) one) zero (entry b zero) := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hF : Γ ⊢[PRAAx] le one (num 4) := num_le (a := 1) (b := 4) (by decide)
  have hW := weighted_root_lt p (num 63) (num 4) one pos hF
  have bv : Γ ⊢[PRAAx] b ≐ scalarVector p (num 4) one b := by
    have e := scale_one_of_fixed p (num 4) _ zero b pos fix
    rw [CoordinateCoefficients.coordinate_scale] at e
    exact e.eqSymm
  have cv : Γ ⊢[PRAAx] coeffScalar p (num 4) (weightedRoot p (num 63) one) zero (entry b zero) ≐
      scalarVector p (num 4) (entry b zero) (basis p (num 4) zero) := by
    have e := scalar_right_congr p (num 4) (entry b zero)
      (MonicCoefficients.unit_basis p (num 4) (weightedRoot p (num 63) one) zero h2 hF hW)
    rw [CoordinateCoefficients.coordinate_scale p (num 4) (entry b zero) (basis p (num 4) zero)] at e
    exact e
  have E : ∀ k : ℕ, k < 4 → (Γ ⊢[PRAAx] rem (one * entry b (num k)) p ≐
      rem (entry b zero * entry (basis p (num 4) zero) (num k)) p) := by
    intro k hk
    rcases k with _ | k
    · exact scalar_entry_zero p b h2
    · have h0 : Γ ⊢[PRAAx] lt zero (num (k + 1)) := num_lt (a := 0) (b := k + 1) (by omega)
      exact scalar_entry_pos p b _ h2 (num_lt hk) h0
        (septic_root_coordinate_zero p b _ hp mod4 miss fix sq h0 (num_lt hk))
  have E0 := E 0 (by decide)
  have E1 := E 1 (by decide)
  have E2 := E 2 (by decide)
  have E3 := E 3 (by decide)
  refine bv.eqTrans (Prf.eqTrans ?_ cv.eqSymm)
  refine packed_vectors_eq_of_entries (num 4) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [h2,E0,E1,E2,E3] using [subst_scalarVector,subst_basis,subst_entry]
  ipra_scope l sh Δ shifting [p,b]
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hl)) as [a3,e3] with [E0,E1,E2,E3]
  · ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ a3)) as [a2,e2] with [E0,E1,E2]
    · ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ a2)) as [a1,e1] with [E0,E1]
      · have e0 := le_antisymm (Common.le_of_lt_succ a1) (zero_le _)
        ipra_rw [e0] using [subst_entry,subst_basis]
        exact E0
      · ipra_rw [e1] using [subst_entry,subst_basis]
        exact E1
    · ipra_rw [e2] using [subst_entry,subst_basis]
      exact E2
  · ipra_rw [e3] using [subst_entry,subst_basis]
    exact E3

/-- The entry zero of the scalar `c·1` is `c mod p`. -/
theorem septic_scalar_entry (p c : PTm n) (h2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] entry (coeffScalar p (num 4) (weightedRoot p (num 63) one) zero c) zero ≐ rem c p := by
  have pos := le_trans Common.one_le_two h2
  have hF : Γ ⊢[PRAAx] le one (num 4) := num_le (a := 1) (b := 4) (by decide)
  have hW := weighted_root_lt p (num 63) (num 4) one pos hF
  have h04 : Γ ⊢[PRAAx] lt zero (num 4) := num_lt (a := 0) (b := 4) (by decide)
  have e := scalar_right_congr p (num 4) c
    (MonicCoefficients.unit_basis p (num 4) (weightedRoot p (num 63) one) zero h2 hF hW)
  rw [CoordinateCoefficients.coordinate_scale p (num 4) c (basis p (num 4) zero)] at e
  have read := LeanProofs.IPRA.Algebra.FiniteAlgebra.basis_at p (num 4) zero zero h2 h04
  have r1 : Γ ⊢[PRAAx] entry (basis p (num 4) zero) zero ≐ one := read.eqTrans (eqb_of_eq (.eqRefl _))
  exact (entry_congr e (.eqRefl zero)).eqTrans ((scalar_vector_at _ _ _ _ _ h04).eqTrans
    (congrAp2 remF ((congrMul (.eqRefl c) r1).eqTrans ((mul_comm _ _).eqTrans (one_mul _))) (.eqRefl _)))

/-- The scalar of a square root of one squares to one, so `p ∤ b_0`. -/
theorem septic_root_unit (p b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (miss : Γ ⊢[PRAAx] noRoot p (num 7))
    (fix : Γ ⊢[PRAAx] coeffMul p (num 4) (weightedRoot p (num 63) one) zero
      (coeffUnit p (num 4) (weightedRoot p (num 63) one) zero) b ≐ b)
    (sq : Γ ⊢[PRAAx] coeffMul p (num 4) (weightedRoot p (num 63) one) zero
      (coeffUnit p (num 4) (weightedRoot p (num 63) one) zero)
      (coeffMul p (num 4) (weightedRoot p (num 63) one) zero b b) ≐
        coeffUnit p (num 4) (weightedRoot p (num 63) one) zero) :
    Γ ⊢[PRAAx] rem (entry b zero * entry b zero) p ≐ one ⋏ neg (dvd p (entry b zero)) := by
  let W := weightedRoot p (num 63) one
  let b0 := entry b zero
  have h2 := hp.andE₁
  have hM := prime_eq_succ_pred hp
  have pos := le_trans Common.one_le_two h2
  have hF : Γ ⊢[PRAAx] le one (num 4) := num_le (a := 1) (b := 4) (by decide)
  have hW : Γ ⊢[PRAAx] lt W (pw p (num 4)) := weighted_root_lt p (num 63) (num 4) one pos hF
  have one_small : Γ ⊢[PRAAx] rem one p ≐ one := Euler.rem_small h2 h2
  have bs := septic_root_scalar p b hp mod4 miss fix sq
  have u1 : Γ ⊢[PRAAx] coeffScalar p (num 4) W zero one ≐ coeffUnit p (num 4) W zero :=
    coeff_scalar_of_one p (num 4) W zero one h2 hF hW one_small
  have bb : Γ ⊢[PRAAx] coeffMul p (num 4) W zero b b ≐ coeffScalar p (num 4) W zero (b0 * b0) :=
    (mul_pair_congr _ _ _ _ bs bs).eqTrans (coeff_scalar_mul p (num 4) W zero b0 b0 h2 hF hW)
  have left : Γ ⊢[PRAAx] coeffMul p (num 4) W zero (coeffUnit p (num 4) W zero)
      (coeffScalar p (num 4) W zero (b0 * b0)) ≐ coeffScalar p (num 4) W zero (one * (b0 * b0)) :=
    (mul_pair_congr _ _ _ _ u1.eqSymm (.eqRefl _)).eqTrans (coeff_scalar_mul p (num 4) W zero _ _ h2 hF hW)
  have chain : Γ ⊢[PRAAx] coeffScalar p (num 4) W zero (one * (b0 * b0)) ≐ coeffScalar p (num 4) W zero one :=
    left.eqSymm.eqTrans ((mul_pair_congr _ _ _ _ (.eqRefl _) bb).eqSymm.eqTrans (sq.eqTrans u1.eqSymm))
  have ent := (septic_scalar_entry p _ h2).eqSymm.eqTrans
    ((entry_congr chain (.eqRefl zero)).eqTrans (septic_scalar_entry p one h2))
  have sq1 : Γ ⊢[PRAAx] rem (b0 * b0) p ≐ one :=
    (congrAp2 remF (one_mul _).eqSymm (.eqRefl _)).eqTrans (ent.eqTrans one_small)
  refine .andI sq1 (.impI ?_)
  have z : ((dvd p b0) :: Γ) ⊢[PRAAx] rem (b0 * b0) p ≐ zero :=
    (LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate.rem_mul_congr2 hM.wk
      (Prf.hyp0.eqTrans (rem_zero p).eqSymm) (.eqRefl _)).eqTrans
      ((congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans (rem_zero p))
  exact succ_ne_zero (sq1.wk.eqSymm.eqTrans z)

end Scalar

#print axioms quarter_big
#print axioms septic_root_coordinate_zero
#print axioms scalar_entry_zero
#print axioms scalar_entry_pos
#print axioms septic_root_scalar
#print axioms septic_scalar_entry
#print axioms septic_root_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
