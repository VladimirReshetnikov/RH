import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedCharacterSquare
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelSampleProduct

/-! Read the computed square packet at the original Gaussian sampling clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedCharacterSquareSamples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem)
open GeneratedExponentTables (block count block_entry rawAt)
open RawExponentTableProgram (rawDigit totientT)
open GeneratedCharacterSquare (squareIndex squareRaw squareResidue squareSourceDigit square_raw_digit square_index_lookup)
open ChangedLevelExponentPacketValidity (sourceDigit_read)
open ChangedLevelCharacterSamples (sample)
open ChangedLevelUnitProducts (unit_rem_product)
open ChangedLevelPrimePrefix (source_sample_zero)
open ChangedLevelSampleProduct (sample_product)
open NonprincipalExponentCoefficient (valueRow subst_valueRow)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterCyclicRootMultiplication (cyclicProductBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem value_row_congr (c : PTm n) {C C' h h' r r' : PTm n}
    (hOrder : Γ ⊢[PRAAx] h ≐ h') (hDigit : Γ ⊢[PRAAx] entry C r ≐ entry C' r') :
    Γ ⊢[PRAAx] valueRow C h c r ≐ valueRow C' h' c r' := by
  unfold valueRow
  ipra_congr (qmul (StandardGaussianFiniteFolds.naturalPoint (monus one (eqb (var 0) zero)))
    (CharacterRootObservation.rootSample (var 1) (var 2) (monus (var 0) one)) : PTm 3)
    with [hDigit,.eqRefl c,hOrder]
    using [GaussianRationalHorner.subst_qmul,NonprincipalExponentCoefficient.subst_naturalPoint,
      CharacterRootObservation.subst_rootSample,subst_eqb,PTm.subst_monus,one,PTm.subst_succ,PTm.subst_zero]

/-- With the same clock, the sampled square at N is literally the
sampled original character at N², including its zero values. -/
theorem square_sample (q i r c N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt i (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q i r)) :
    Γ ⊢[PRAAx] sample q (squareIndex q i) c N ≐ sample q i c (N*N) := by
  let j := squareIndex q i
  let s := rem N q
  let t := rem (N*N) q
  let T := entry (block q) i
  let U := entry (block q) j
  let M := totientT q
  have idx := square_index_lookup q i r hq hi hr hw
  have hs : Γ ⊢[PRAAx] lt s q := rem_lt' hq N
  have ht : Γ ⊢[PRAAx] lt t q := rem_lt' hq (N*N)
  have rad : Γ ⊢[PRAAx] squareResidue q s ≐ t := (rem_mul_rems N N hq).eqSymm
  have ord : Γ ⊢[PRAAx] fstT U ≐ fstT T :=
    ((congrFst (block_entry q j idx.andE₁)).eqTrans (fst_pair _ _)).eqTrans
      ((congrFst (block_entry q i hi)).eqTrans (fst_pair _ _)).eqSymm
  have read : Γ ⊢[PRAAx] rawDigit (rawAt q j) M s ≐ rawDigit (squareRaw q i) M s := by
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3) with [idx.andE₂,.eqRefl M,.eqRefl s]
  have source : Γ ⊢[PRAAx] squareSourceDigit q i s ≐ rawDigit (rawAt q i) M t := by
    unfold squareSourceDigit
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _,.eqRefl M,rad]
  have digit : Γ ⊢[PRAAx] entry (sndT U) s ≐ entry (sndT T) t :=
    (sourceDigit_read q j s idx.andE₁ hs).eqTrans (read.eqTrans
      ((square_raw_digit q i s hs).eqTrans (source.eqTrans (sourceDigit_read q i t hi ht).eqSymm)))
  exact value_row_congr c ord digit

/-- The literal sampled square is within the ordinary cyclic
multiplication error of the exact rational product of the two
identical samples. The bound covers nonunit N as well. -/
theorem square_sample_product (q i r c N s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt i (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q i r))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    Γ ⊢[PRAAx] distanceBounded (qmul (sample q i c N) (sample q i c N))
      (sample q (squareIndex q i) c N) cyclicProductBudget (unit s) := by
  have reads := square_sample q i r c N hq hi hr hw
  refine .orE (eq_or_ne (gcd N q) one) ?_ ?_
  · exact distance_congr (.eqRefl _) reads.wk.eqSymm (.eqRefl _) (.eqRefl _)
      (sample_product q i c N N s hq.wk hi.wk Prf.hyp0 hc.wk)
  · let Δ := neg (gcd N q ≐ one) :: Γ
    have idx : Δ ⊢[PRAAx] lt (squareIndex q i) (count q) :=
      (square_index_lookup q i r hq.wk hi.wk hr.wk hw.wk).andE₁
    have original := source_sample_zero (Γ := Δ) q i c N hq.wk hi.wk Prf.hyp0
    have square := source_sample_zero (Γ := Δ) q (squareIndex q i) c N hq.wk idx Prf.hyp0
    have prod := (qmul_congr original (.eqRefl (sample q i c N))).eqTrans (qmul_zero_left _)
    exact distance_radius_mono_same (unit_positive s) (zero_le _)
      (distance_congr prod.eqSymm square.eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianRationalPowerDifference.distance_refl_zero qzero (unit s) (unit_positive s)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedCharacterSquareSamples
