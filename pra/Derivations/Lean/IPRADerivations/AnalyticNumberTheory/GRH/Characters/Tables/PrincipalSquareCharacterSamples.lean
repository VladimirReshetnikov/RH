import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedCharacterSquareSamples
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity

/-! When the square character is principal its digit at a unit is one.
At every character clock the original sample at N² is then exactly one,
and at sufficiently late clocks the square of the sample at N
approximates one with the ordinary cyclic multiplication budget. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSquareCharacterSamples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open GaussianRationalReciprocal (qone)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianCoefficientNameBounds (unit)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open GeneratedExponentTables (rawAt block count retained_validity)
open GeneratedCharacterSquare (squareSourceDigit squareResidue)
open RawExponentTableProgram (totientT rawDigit)
open RawCharacterVerifier (nonzeroT)
open ChangedLevelExponentPacketValidity (sourceDigit_read source_support_at)
open ChangedLevelCharacterSamples (sample)
open ChangedLevelSampleProduct (sample_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square_at_unit (q o c N : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hu : Γ ⊢[PRAAx] gcd N q ≐ one)
    (hsmall : Γ ⊢[PRAAx] le (squareSourceDigit q o (rem N q)) one) :
    Γ ⊢[PRAAx] sample q o c (N*N) ≐ qone := by
  let r := rem (N*N) q
  let a := rawDigit (rawAt q o) (totientT q) r
  let C := sndT (entry (block q) o)
  let h := fstT (entry (block q) o)
  have rr : Γ ⊢[PRAAx] squareResidue q (rem N q) ≐ r := (rem_mul_rems N N hq).eqSymm
  have read : Γ ⊢[PRAAx] squareSourceDigit q o (rem N q) ≐ a := by
    unfold squareSourceDigit
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (rawAt q o),.eqRefl (totientT q),rr]
  have small := le_congr read (.eqRefl _) hsmall
  have unit := (ChangedLevelUnitProducts.unit_rem_product N N hq).andE₂.impE (.andI hu hu)
  have bit : Γ ⊢[PRAAx] nonzeroT a ≐ one := (source_support_at q o r ho (rem_lt' hq (N*N))).eqTrans (eqb_of_eq unit)
  have digit : Γ ⊢[PRAAx] a ≐ one := (zero_or_succ a).orE
    (succ_ne_zero' _ (bit.wk.eqSymm.eqTrans (Common.eqb_compl_zero_of_eq Prf.hyp0)))
    (le_antisymm small.wk (Common.one_le_of_pos Prf.hyp0))
  have d : Γ ⊢[PRAAx] entry C r ≐ entry C (rem one q) :=
    ((sourceDigit_read q o r ho (rem_lt' hq (N*N))).eqTrans digit).eqTrans
      ((sourceDigit_read q o (rem one q) ho (rem_lt' hq one)).eqTrans (retained_validity q o ho).andE₁).eqSymm
  have e : Γ ⊢[PRAAx] sample q o c (N*N) ≐ sample q o c one := by
    unfold sample NonprincipalExponentCoefficient.valueRow
    ipra_congr (qmul (StandardGaussianFiniteFolds.naturalPoint (monus one (eqb (var 0) zero)))
      (CharacterRootObservation.rootSample (var 1) (var 2) (monus (var 0) one)) : PTm 3)
      with [d,.eqRefl c,.eqRefl h]
      using [GaussianRationalHorner.subst_qmul,NonprincipalExponentCoefficient.subst_naturalPoint,
        CharacterRootObservation.subst_rootSample,subst_eqb,PTm.subst_monus,one,PTm.subst_succ,PTm.subst_zero]
  exact e.eqTrans (ChangedLevelPrimeIdentity.character_sample_one q o c hq ho)

theorem product_at_unit (s q o c N : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hu : Γ ⊢[PRAAx] gcd N q ≐ one)
    (hsmall : Γ ⊢[PRAAx] le (squareSourceDigit q o (rem N q)) one)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    Γ ⊢[PRAAx] distanceBounded (qmul (sample q o c N) (sample q o c N)) qone cyclicProductBudget (unit s) :=
  distance_congr (.eqRefl _) (square_at_unit q o c N hq ho hu hsmall) (.eqRefl _) (.eqRefl _)
    (sample_product q o c N N s hq ho hu hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSquareCharacterSamples
