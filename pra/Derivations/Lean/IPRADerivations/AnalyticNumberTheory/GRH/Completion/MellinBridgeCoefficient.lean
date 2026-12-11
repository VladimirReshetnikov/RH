import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPrimeWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterProgressionColumn
import IPRADerivations.DiophantineNumberTheory.EllipticDenominators
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.LogicTactics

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
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_zero_left)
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
  ipra_gauss_eq with [GaussianRationalNaturalScale.natural_point_represents t]
    using [StandardGaussianFiniteFolds.naturalPoint, GaussianRationalNaturalScale.naturalPoint]

/-! ### The twist factor at twist zero -/

private theorem sum_zero_left {x y : PTm n} (h : Γ ⊢[PRAAx] x+y ≐ zero) : Γ ⊢[PRAAx] x ≐ zero :=
  le_antisymm (le_congr (.eqRefl _) h (le_add_right x y)) (zero_le x)

private theorem sum_zero_right {x y : PTm n} (h : Γ ⊢[PRAAx] x+y ≐ zero) : Γ ⊢[PRAAx] y ≐ zero :=
  le_antisymm (le_congr (.eqRefl _) h (le_add_left y x)) (zero_le y)

/-- **Twist zero.** For `m ≥ 2` the twist factor `1 − (m|0)` is one. -/
theorem untwisted_residue (q m : PTm n) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] twistedResidue zero q m ≐ eqb (rem m q) (rem one q) := by
  have split : Γ ⊢[PRAAx] inst2 quadP m zero+inst2 quadM m zero ≐ zero :=
    (qc_quad_split m zero).eqTrans
      ((Common.congrEqb (DiophantineNumberTheory.EllipticDenominators.gcd_zero_right m) (.eqRefl _)).eqTrans
        (eqb_of_ne (.impI (le_lt_absurd _ (hm.wk) (le_congr (congrSucc Prf.hyp0.eqSymm) (.eqRefl _) (le_refl _))))))
  unfold twistedResidue
  exact (congrMul (.eqRefl _) ((congrAdd (congrMonus (.eqRefl one) (sum_zero_left split))
    (sum_zero_right split)).eqTrans ((add_zero _).eqTrans (monus_zero one)))).eqTrans (Common.mul_one_right _)

/-- The integer one carries no von Mangoldt weight. -/
theorem log_weight_one (l : PTm n) : Γ ⊢[PRAAx] logWeight l one ≐ qzero := by
  have off : Γ ⊢[PRAAx] indicator (one : PTm n) ≐ zero := by
    refine .orE (Foundations.BoundedSyntax.bit_cases _ _ :
      Γ ⊢[PRAAx] (indicator (one : PTm n) ≐ zero) ⋎ (indicator (one : PTm n) ≐ one)) Prf.hyp0 ?_
    let Δ := (indicator (one : PTm n) ≐ one) :: Γ
    have sup := indicator_support (Γ := Δ) one Prf.hyp0
    exact le_lt_absurd _ (le_congr (.eqRefl _) sup.andE₂.andE₂ (le_trans sup.andE₁.andE₁
      (le_congr (pw_one _) (.eqRefl _)
        (PowerCleared.pw_le_exp (AnalyticNumberTheory.ValuationMul.p_pos sup.andE₁.andE₁) sup.andE₂.andE₁))))
      (le_refl _)
  unfold logWeight
  ipra_rw [off, standard_natural zero, GaussianRationalNaturalScale.natural_point_zero, qmul_zero_left]
    using [NonprincipalExponentCoefficient.subst_naturalPoint]

/-! ### The scaled coefficient -/

private theorem residue_read (s : SmoothingData) (q m x : PTm n)
    (twist : Γ ⊢[PRAAx] scalarAt s.twist x ≐ zero) (modulus : Γ ⊢[PRAAx] scalarAt s.modulus x ≐ q) :
    Γ ⊢[PRAAx] twistedResidue (scalarAt s.twist x) (scalarAt s.modulus x) m ≐ twistedResidue zero q m := by
  ipra_congr (twistedResidue (var 0) (var 1) (var 2) : PTm 3) with [twist,modulus,.eqRefl m]
    using [twistedResidue,subst_inst2,subst_eqb,subst_ap2,PTm.subst_mul,PTm.subst_monus,PTm.subst_add,
      PTm.subst_succ,PTm.subst_zero]

/-- The two residue tests agree: `[m ≡ 1 (q)]` read through `m` and through `m − 1`. -/
private theorem residue_bits (q m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] eqb (rem m q) (rem one q) ≐ residueBit m q :=
  .orE (eq_or_ne (rem (monus m one) q) zero)
    ((eqb_of_eq ((residue_iff_identity m q hm hq).wk.iffMp Prf.hyp0)).eqTrans (eqb_of_eq Prf.hyp0).eqSymm)
    ((eqb_of_ne (.impI (.impE Prf.hyp1 ((residue_iff_identity m q hm hq).wk.wk.iffMpr Prf.hyp0)))).eqTrans
      (eqb_of_ne Prf.hyp0).eqSymm)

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
  ipra_rcases eq_or_ne m one as h1 | hne with [hq, hm, twist, modulus, row]
  · have zeroW : ((m ≐ one) :: Γ) ⊢[PRAAx] W ≐ qzero := by
      dsimp only [W]
      ipra_rw [h1, log_weight_one l] using [RetainedEulerWeightedProduct.subst_logWeight]
    ipra_gauss_eq with [row, zeroW]
  · have rEq : (neg (m ≐ one) :: Γ) ⊢[PRAAx] R ≐ residueBit m q :=
      (residue_read s q m x twist modulus).eqTrans
        ((untwisted_residue q m (Order.lt_of_le_of_ne hm (Order.ne_symm hne))).eqTrans
          (residue_bits q m hm hq))
    have hR : (neg (m ≐ one) :: Γ) ⊢[PRAAx] GaussianRationalNaturalScale.naturalPoint R ≐
        GaussianRationalNaturalScale.naturalPoint (residueBit m q) := by
      ipra_rw [← standard_natural R, rEq, standard_natural (residueBit m q)]
        using [NonprincipalExponentCoefficient.subst_naturalPoint]
    unfold progressionValue
    ipra_gauss_eq with [row, hR, standard_natural C,
      GaussianRationalNaturalScale.natural_point_mul C (residueBit m q),
      standard_natural (C * residueBit m q)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgeCoefficient
