import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPrimeWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterProgressionColumn
import IPRADerivations.DiophantineNumberTheory.EllipticDenominators

/-!
# The prime coefficient of the Mellin quadrature against the progression weight of the class sum

The Mellin Dirichlet atom at the integer `m` carries the coefficient `primeRow s m x`, the source
coefficient `m·c(m)` of the smoothing data `s` divided by its factorial mass. By
`PrimeRemainderMellinPrimeWeight.normalized_prime_at_euler_clock` this is exactly
`twistedResidue d q m · logWeight l m` when the mesh of the source is the logarithm mesh of the
clock `l` and the horizon covers `mesh l · m`; here `d` and `q` are the twist and the modulus of
the source and `twistedResidue d q m = [m ≡ 1 (q)]·(1 − (m|d))`.

The class sum of `StageOneOverlapClassSum` carries `logWeight l t · progressionValue q t`, with
`progressionValue q t = (count q + 1)·[t ≡ 1 (q)]` and the same `logWeight` (at `l` equal to the
phase precision of the heads). So the two roundings of `Λ` agree exactly; no error term arises.
This module proves:

* `untwisted_residue`: with twist `0` the twist factor is `1` at every `m ≥ 2`:
  `twistedResidue 0 q m = [m ≡ 1 (q)]` (`gcd(m, 0) = m ≠ 1` makes both quadratic bits vanish).
* `log_weight_one`: `logWeight l 1 = 0` (the integer `1` is not a prime power).
* `scaled_prime_row`: for a source with twist `0` and modulus `q`, for `1 ≤ m ≤ cutoff`,

      (count q + 1) · primeRow s m x = logWeight l m · progressionValue q m.

Not proved here: the twisted part. For a source with a nonzero twist `d` the coefficient is
`[m ≡ 1 (q)]·(1 − (m|d))·logWeight l m`, and the term `−[m ≡ 1 (q)]·(m|d)·logWeight l m` is not
treated in this module; `scaled_prime_row` is the coefficient identity of the untwisted
quadrature (twist `0`) only.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgeCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero canonical_unique ofGaussian_canonical represents_congr)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GeneratedExponentTables (count)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open PrimeRemainderMellinPrimeRows (primeRow)
open PrimeRemainderMellinPrimeWeight (normalized_prime_at_euler_clock)
open RetainedCharacterProgressionColumn (progressionValue residueBit residue_iff_identity)
open RetainedEulerWeightedProduct (logWeight)
open RetainedPrimePowerCoefficients (indicator indicator_support)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The two natural embeddings -/

/-- The natural point of the character code and the scaled natural point are the same number. -/
theorem standard_natural (t : PTm n) :
    Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint t ≐ GaussianRationalNaturalScale.naturalPoint t := by
  have side : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.scale t ComplexLogarithmRemainder.oneCode)
      (ComplexLogarithmRemainder.code (ZT.ofNat t) (ZT.ofNat zero)) := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,GaussianRootAlgebra.re_one,
        GaussianRootAlgebra.im_one,ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,
        ZT.toZ_ofNat]
    all_goals try ipra_simps
    all_goals ring
  exact canonical_unique _ _ _ one (ofGaussian_canonical _ _ (le_refl _)) (ofGaussian_canonical _ _ (le_refl _))
    (le_refl _) (GaussianRationalHorner.ofGaussian_represents _ one (le_refl _))
    (represents_congr (.eqRefl _) side (.eqRefl _) (GaussianRationalNaturalScale.natural_point_represents t))

private theorem standard_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint a ≐ StandardGaussianFiniteFolds.naturalPoint b := by
  ipra_congr (StandardGaussianFiniteFolds.naturalPoint (var 0) : PTm 1) with [h]
    using [NonprincipalExponentCoefficient.subst_naturalPoint]

/-! ### The twist factor at twist zero -/

private theorem sum_zero_left {x y : PTm n} (h : Γ ⊢[PRAAx] x+y ≐ zero) : Γ ⊢[PRAAx] x ≐ zero :=
  le_antisymm (le_congr (.eqRefl _) h (le_add_right x y)) (zero_le x)

private theorem sum_zero_right {x y : PTm n} (h : Γ ⊢[PRAAx] x+y ≐ zero) : Γ ⊢[PRAAx] y ≐ zero :=
  le_antisymm (le_congr (.eqRefl _) h (le_add_left y x)) (zero_le y)

/-- **Twist zero.** For `m ≥ 2` the twist factor `1 − (m|0)` is one. -/
theorem untwisted_residue (q m : PTm n) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] twistedResidue zero q m ≐ eqb (rem m q) (rem one q) := by
  have ne : Γ ⊢[PRAAx] neg (m ≐ succ zero) :=
    .impI (le_lt_absurd _ (hm.wk) (le_congr (congrSucc Prf.hyp0.eqSymm) (.eqRefl _) (le_refl _)))
  have split : Γ ⊢[PRAAx] inst2 quadP m zero+inst2 quadM m zero ≐ zero :=
    (qc_quad_split m zero).eqTrans
      ((Common.congrEqb (DiophantineNumberTheory.EllipticDenominators.gcd_zero_right m) (.eqRefl _)).eqTrans
        (eqb_of_ne ne))
  have hP := sum_zero_left split
  have hM := sum_zero_right split
  unfold twistedResidue
  exact (congrMul (.eqRefl _) ((congrAdd (congrMonus (.eqRefl one) hP) hM).eqTrans
    ((add_zero _).eqTrans (monus_zero one)))).eqTrans (Common.mul_one_right _)

/-- The integer one carries no von Mangoldt weight. -/
theorem log_weight_one (l : PTm n) : Γ ⊢[PRAAx] logWeight l one ≐ qzero := by
  have cases : Γ ⊢[PRAAx] (indicator (one : PTm n) ≐ zero) ⋎ (indicator (one : PTm n) ≐ one) := by
    unfold indicator
    exact Foundations.BoundedSyntax.bit_cases _ _
  have off : Γ ⊢[PRAAx] indicator (one : PTm n) ≐ zero := by
    refine .orE cases Prf.hyp0 ?_
    let Δ := (indicator (one : PTm n) ≐ one) :: Γ
    have sup := indicator_support (Γ := Δ) one Prf.hyp0
    have big : Δ ⊢[PRAAx] le two (pw (RetainedPrimePowerCoefficients.base one) (RetainedPrimePowerCoefficients.exponent one)) :=
      le_trans sup.andE₁.andE₁
        (le_congr (pw_one _) (.eqRefl _)
          (PowerCleared.pw_le_exp (AnalyticNumberTheory.ValuationMul.p_pos sup.andE₁.andE₁) sup.andE₂.andE₁))
    exact le_lt_absurd _ (le_congr (.eqRefl _) sup.andE₂.andE₂ big) (le_refl _)
  unfold logWeight
  exact (qmul_congr ((standard_congr off).eqTrans
    ((standard_natural zero).eqTrans GaussianRationalNaturalScale.natural_point_zero)) (.eqRefl _)).eqTrans
    (qmul_zero_left _)

/-! ### The scaled coefficient -/

private theorem log_weight_congr (l : PTm n) {m m' : PTm n} (h : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] logWeight l m ≐ logWeight l m' := by
  ipra_congr (logWeight (var 0) (var 1) : PTm 2) with [.eqRefl l,h] using [RetainedEulerWeightedProduct.subst_logWeight]

private theorem residue_read (s : SmoothingData) (q m x : PTm n)
    (twist : Γ ⊢[PRAAx] scalarAt s.twist x ≐ zero) (modulus : Γ ⊢[PRAAx] scalarAt s.modulus x ≐ q) :
    Γ ⊢[PRAAx] twistedResidue (scalarAt s.twist x) (scalarAt s.modulus x) m ≐ twistedResidue zero q m := by
  ipra_congr (twistedResidue (var 0) (var 1) (var 2) : PTm 3) with [twist,modulus,.eqRefl m]
    using [twistedResidue,subst_inst2,subst_eqb,subst_ap2,PTm.subst_mul,PTm.subst_monus,PTm.subst_add,
      PTm.subst_succ,PTm.subst_zero]

/-- The two residue tests agree: `[m ≡ 1 (q)]` read through `m` and through `m − 1`. -/
private theorem residue_bits (q m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] eqb (rem m q) (rem one q) ≐ residueBit m q := by
  have iff := residue_iff_identity m q hm hq
  unfold residueBit
  refine .orE (eq_or_ne (rem (monus m one) q) zero) ?_ ?_
  · exact (eqb_of_eq (iff.wk.iffMp Prf.hyp0)).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
  · have off : (neg (rem (monus m one) q ≐ zero)) :: Γ ⊢[PRAAx] neg (rem m q ≐ rem one q) :=
      .impI (.impE Prf.hyp1 (iff.wk.wk.iffMpr Prf.hyp0))
    exact (eqb_of_ne off).eqTrans (eqb_of_ne Prf.hyp0).eqSymm

/-- **Coefficient identity.** For a source with twist zero and modulus `q`, the Mellin prime
coefficient times `count q + 1` is the class-sum weight `logWeight l m · progressionValue q m`. -/
theorem scaled_prime_row (s : SmoothingData) (q l m x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) (hX : Γ ⊢[PRAAx] le m (scalarAt s.cutoff x))
    (twist : Γ ⊢[PRAAx] scalarAt s.twist x ≐ zero) (modulus : Γ ⊢[PRAAx] scalarAt s.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt s.mesh x ≐ GammaEulerConstantName.mesh l)
    (hL : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh l*m) (scalarAt s.horizon x)) :
    Γ ⊢[PRAAx] qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q))) (primeRow s m x) ≐
      qmul (logWeight l m) (progressionValue q m) := by
  let C := succ (count q)
  let W := logWeight l m
  let R := twistedResidue (scalarAt s.twist x) (scalarAt s.modulus x) m
  have row := normalized_prime_at_euler_clock s l m x hm hX mesh hL
  -- primeRow s m x ≐ qmul (naturalPoint R) W, with the scaled natural point
  refine .orE (eq_or_ne m one) ?_ ?_
  · let Δ := (m ≐ one) :: Γ
    have zeroW : Δ ⊢[PRAAx] W ≐ qzero := (log_weight_congr l Prf.hyp0).eqTrans (log_weight_one l)
    have left : Δ ⊢[PRAAx] qmul (StandardGaussianFiniteFolds.naturalPoint C) (primeRow s m x) ≐ qzero :=
      (qmul_congr (.eqRefl _) (row.wk.eqTrans ((qmul_congr (.eqRefl _) zeroW).eqTrans (qmul_zero_right _)))).eqTrans
        (qmul_zero_right _)
    have right : Δ ⊢[PRAAx] qmul W (progressionValue q m) ≐ qzero :=
      (qmul_congr zeroW (.eqRefl _)).eqTrans (qmul_zero_left _)
    exact left.eqTrans right.eqSymm
  · let Δ := neg (m ≐ one) :: Γ
    have two_le : Δ ⊢[PRAAx] le two m := Order.lt_of_le_of_ne hm.wk (Order.ne_symm Prf.hyp0)
    have bit : Δ ⊢[PRAAx] R ≐ residueBit m q :=
      (residue_read s q m x twist.wk modulus.wk).eqTrans
        ((untwisted_residue q m two_le).eqTrans (residue_bits q m hm.wk hq.wk))
    have scaled : Δ ⊢[PRAAx] GaussianRationalNaturalScale.naturalPoint R ≐
        StandardGaussianFiniteFolds.naturalPoint (residueBit m q) :=
      (standard_natural R).eqSymm.eqTrans (standard_congr bit)
    have prod : Δ ⊢[PRAAx] qmul (StandardGaussianFiniteFolds.naturalPoint C)
        (StandardGaussianFiniteFolds.naturalPoint (residueBit m q)) ≐ progressionValue q m :=
      (qmul_congr (standard_natural C) (standard_natural _)).eqTrans
        ((GaussianRationalNaturalScale.natural_point_mul C (residueBit m q)).eqTrans (standard_natural _).eqSymm)
    exact (qmul_congr (.eqRefl _) (row.wk.eqTrans (qmul_congr scaled (.eqRefl _)))).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr prod (.eqRefl _)).eqTrans (qmul_commutative _ _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgeCoefficient
