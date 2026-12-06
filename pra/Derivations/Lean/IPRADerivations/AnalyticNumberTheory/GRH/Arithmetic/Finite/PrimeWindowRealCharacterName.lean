import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealCharacterSamples
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelAlignedRawPrefix
import IPRADerivations.Analysis.Names.Rates.GaussianNamedDiagonalRate

/-! The original raw analytic name agrees with the descended fixed-level
name, without any finite Euler correction. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealCharacterName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelAlignedRawPrefix (alignedCutoff aligned_cutoff_exact cofinal_start cutoffs_ordered sharedRootClock
  shared_root_guards sourceCost source_name_against_aligned_prefix subst_sourceCost)
open ComplexQuarticDyadicTail (subst_dyadic)
open CorrectedCharacterWeightedTail (body)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNamedDiagonalRate (diagonalRate cross_of_diagonal_rate)
open GaussianNameEquivalence (crossEquivalent)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (subst_binaryLength)
open GeneratedExponentTables (count subst_count)
open GeneratedRealCharacterDigits (squarePrincipal subst_squarePrincipal)
open PrimeWindowPeriodicCharacter (quotient_divides quotient_le)
open PrimeWindowRealCharacterSamples (prefix_eq)
open PrimeWindowRealDescendedPacket (lowOrdinal ordinal_lookup subst_lowOrdinal)
open RawCharacterPrunedSampling (inputPrecision shortCutoff shortPrefix stridedComparisonCost
  strided_name_against_prefix subst_stridedComparisonCost)
open RawCharacterStridedName (nameF data source name_pointCN subst_data subst_source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

private def cost (M k R stride : PTm n) :=
  sourceCost (M*M) (quo (pw M k) (M*M)) R stride+stridedComparisonCost (pw M k) R stride

ipra_subst cost [subst_sourceCost,subst_stridedComparisonCost,subst_ap2,PTm.subst_add,PTm.subst_mul]

private theorem short_prefix_index (q o c K p a b u v D : PTm n) {N L : PTm n}
    (e : Γ ⊢[PRAAx] N ≐ L) :
    Γ ⊢[PRAAx] shortPrefix N q o c K p a b u v D ≐ shortPrefix L q o c K p a b u v D :=
  GaussianRationalFiniteSum.sum_index_congr body e (.eqRefl _)

private theorem same_precision (s M k o a b u v D R stride : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (hh : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (h : Γ ⊢[PRAAx] source (pw M k) o a b u v D R stride) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF s (data (M*M) (lowOrdinal M k o) a b u v D R stride))
      (ap2 nameF s (data (pw M k) o a b u v D R stride)) (cost M k R stride) (unit s) := by
  let P := pw M k
  let Q := M*M
  let j := lowOrdinal M k o
  let m := quo P Q
  let t := s+R
  let L := shortCutoff Q (stride*t)
  let H := shortCutoff P (stride*t)
  let N := alignedCutoff Q m t stride
  let nClock := inputPrecision s N
  let c := sharedRootClock s Q m t stride
  let X := ap2 nameF s (data Q j a b u v D R stride)
  let Y := ap2 nameF s (data P o a b u v D R stride)
  have hM' := le_of_lt hM
  have hQ' := Common.one_le_mul M M hM' hM'
  have hQ := Common.pos_of_one_le hQ'
  have hdiv := quotient_divides M k hM' hk
  have factor : Γ ⊢[PRAAx] P ≐ Q*m := eq_of_dvd' hQ hdiv
  have mPos : Γ ⊢[PRAAx] le one m := Division.le_quo_of_mul_le hQ
    (le_congr (Common.mul_one_right Q).eqSymm (.eqRefl P) (quotient_le M k hM' hk))
  have decoded : Γ ⊢[PRAAx] N ≐ H :=
    (aligned_cutoff_exact Q m t stride).eqTrans (congrMul factor.eqSymm (.eqRefl _))
  have hStride := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have start : Γ ⊢[PRAAx] le R L := cofinal_start s Q R stride hQ' hStride
  have startHigh : Γ ⊢[PRAAx] le R H :=
    le_congr (.eqRefl _) decoded (le_trans start (cutoffs_ordered Q m t stride mPos))
  have live := (ordinal_lookup M k o hM h4 hk ho hh).andE₁
  have hl : Γ ⊢[PRAAx] source Q j a b u v D R stride :=
    .andI hQ' (.andI live h.andE₂.andE₂)
  have guards := shared_root_guards (Γ := Γ) s Q m t stride
  have low := (source_name_against_aligned_prefix s t Q m j c nClock nClock a b u v D R stride
    hl mPos (le_add_right _ _) start guards.andE₂ guards.andE₁ (le_refl _) (le_refl _)).andE₁
  have clockEq : Γ ⊢[PRAAx] inputPrecision s H ≐ nClock := by
    change Γ ⊢[PRAAx] inputPrecision s H ≐ inputPrecision s N
    ipra_congr (inputPrecision (var 0) (var 1) : PTm 2)
      with [.eqRefl s,decoded.eqSymm] using [inputPrecision, subst_binaryLength]
  have high := strided_name_against_prefix s t P o c nClock nClock a b u v D R stride
    h (le_add_right _ _) startHigh (le_congr (congrAdd clockEq (.eqRefl (num 526))).eqSymm (.eqRefl _) guards.andE₁)
    (le_congr clockEq.eqSymm (.eqRefl _) (le_refl nClock))
    (le_congr clockEq.eqSymm (.eqRefl _) (le_refl nClock))
  have atLow : Γ ⊢[PRAAx] shortPrefix H P o c nClock nClock a b u v D ≐
      shortPrefix N Q j c nClock nClock a b u v D :=
    (short_prefix_index P o c nClock nClock a b u v D decoded.eqSymm).eqTrans
      (prefix_eq M k o N c nClock nClock a b u v D hM h4 hk ho hh)
  have near := distance_congr (.eqRefl _) atLow (.eqRefl _) (.eqRefl _) high
  exact distance_triangle_same X _ Y _ _ _ (unit_positive s) low
    (distance_symmetric _ _ _ _ (unit_positive s) near)

/-- Cross-equivalence of the genuine weighted raw names at the two
levels, with their original common physical arguments. -/
theorem cross_agreement (M k o a b u v D R stride : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (hh : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (h : Γ ⊢[PRAAx] source (pw M k) o a b u v D R stride) :
    Γ ⊢[PRAAx] crossEquivalent nameF nameF (data (M*M) (lowOrdinal M k o) a b u v D R stride)
      (data (pw M k) o a b u v D R stride) := by
  let P := pw M k
  let Q := M*M
  let j := lowOrdinal M k o
  let x := data Q j a b u v D R stride
  let y := data P o a b u v D R stride
  have hM' := le_of_lt hM
  have hQ := Common.one_le_mul M M hM' hM'
  have live := (ordinal_lookup M k o hM h4 hk ho hh).andE₁
  have hl : Γ ⊢[PRAAx] source Q j a b u v D R stride :=
    .andI hQ (.andI live h.andE₂.andE₂)
  have rates : Γ ⊢[PRAAx] diagonalRate nameF nameF x y (cost M k R stride) := by
    unfold diagonalRate
    ipra_enter [] with [hM,h4,hk,ho,hh,h] using
      [x,y,P,Q,j,subst_data,subst_lowOrdinal,subst_count,subst_cost,subst_source,subst_squarePrincipal,
        subst_ap2,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,dvd]
    exact same_precision (var 0) (Syn.shift M) (Syn.shift k) (Syn.shift o) (Syn.shift a) (Syn.shift b)
      (Syn.shift u) (Syn.shift v) (Syn.shift D) (Syn.shift R) (Syn.shift stride) hM h4 hk ho hh h
  exact cross_of_diagonal_rate nameF nameF x y (cost M k R stride)
    (name_pointCN Q j a b u v D R stride hl) (name_pointCN P o a b u v D R stride h) rates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealCharacterName
