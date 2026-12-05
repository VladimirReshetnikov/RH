import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FiveCharacterCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourResiduePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterRows

/-! The original modulus-five weighted prefix has magnitude at least
one part in 128 at every paid complete-period cutoff on the real axis. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterAxis
open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qadd qmul qadd_canonical)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianCoefficientNameBounds (unit)
open GeneratedExponentTables (count block)
open ChangedLevelPrimePrefix (prefixData)
open ChangedLevelCharacterSamples (sample subst_sample)
open CorrectedCharacterWeightedTail (body)
open RawCharacterPrunedSampling (shortPrefix)
open FourResidueAxisMargin (cycle)
open RetainedCharacterCycle (cycleSum)
open GaussianRationalLowerBounds (lower lower_congr)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedCharacterDyadicCycle (cycleSamplePrecision)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem period : FourResiduePrefix.periodLaw 5 1 3 := by
  intro n Δ M o c K p a b tp tn den ho hd axis
  let q : PTm n := num 5
  let B := M*q
  let x := prefixData q o c K p a b tp tn den
  let r := one+one (n := n)
  let t := num 3+one (n := n)
  let R (v : PTm n) := radiusPoint (rootWeight K a b (B+v)) (unit K)
  let Z := sample q o c
  let S (j : PTm n) := sum body j x
  have hq : Δ ⊢[PRAAx] le two q := Foundations.NumeralPrimes.num_le (a := 2) (b := 5) (by decide)
  have pos := le_trans Common.one_le_two hq
  have oneRow := TwoResidueCharacterRows.identity q o c K p a b tp tn den M B hq ho hd axis (by dsimp only [B]; ipra_ring)
  have next (v j : PTm n) (before : Δ ⊢[PRAAx] lt v q) (idx : Δ ⊢[PRAAx] succ j ≐ B+v) :=
    (GaussianRationalFiniteSum.sum_succ body j x).eqTrans (qadd_congr (.eqRefl _) (TwoResidueCharacterRows.second q v o c K p a b tp tn den M j pos before hd axis idx))
  have h1 := (GaussianRationalFiniteSum.sum_succ body B x).eqTrans (qadd_congr (.eqRefl _) oneRow)
  have h2 := (next r (succ B) (le_of_eq_add (d := num 2) (by dsimp only [r,q]; ipra_ring)) (by dsimp only [r]; ipra_ring)).eqTrans
    ((qadd_congr h1 (.eqRefl _)).eqTrans (qadd_associative _ _ _))
  have h3 := (next (num 3) (succ (succ B)) (Foundations.NumeralPrimes.num_lt (a := 3) (b := 5) (by decide)) (by ipra_ring)).eqTrans
    ((qadd_congr h2 (.eqRefl _)).eqTrans (qadd_associative _ _ _))
  have h4 := (next t (succ (succ (succ B))) (le_of_eq_add (d := zero) (by dsimp only [t,q]; ipra_ring)) (by dsimp only [t]; ipra_ring)).eqTrans
    ((qadd_congr h3 (.eqRefl _)).eqTrans (qadd_associative _ _ _))
  let last := succ (succ (succ (succ B)))
  have mult : Δ ⊢[PRAAx] dvd q (succ last) :=
    (div_mod_unique_at (q := succ M) (r := zero) (Common.pos_of_one_le pos)
      (by dsimp only [last,B,q]; ipra_ring) pos).andE₂
  have skip := TwoResidueCharacterRows.zero_of_factor q q o c K p a b tp tn den last pos hq ho (dvd_self _) mult
  have final := (GaussianRationalFiniteSum.sum_succ body last x).eqTrans
    ((qadd_congr h4 skip).eqTrans (qadd_zero_right _ (qadd_canonical _ _)))
  exact (sum_index_congr body (m := succ M*q) (l := succ last) (by dsimp only [last,B,q]; ipra_ring) (.eqRefl x)).eqTrans final

private theorem cycle_at (o c : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num 5))) :
    let q : PTm n := num 5
    let T := entry (block q) o
    let z := sample q o c
    Γ ⊢[PRAAx] cycleSum (sndT T) q (fstT T) c ≐ cycle (z (one+one)) (z (num 3)) (z (num 3+one)) := by
  intro q T z
  have value (u v : PTm n) (e : Γ ⊢[PRAAx] u ≐ v) : Γ ⊢[PRAAx] z u ≐ z v := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl q,.eqRefl o,.eqRefl c,e] using [subst_sample]
  exact (FiveCharacterCycle.readback o c ho).eqTrans (qadd_congr
    (qadd_congr (qadd_congr (.eqRefl _) (value _ _ (by ipra_ring))) (.eqRefl _)) (value _ _ (by ipra_ring)))

theorem prefix_lower (M o c K p a b tp tn den s : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (count (num 5))) (hb : Γ ⊢[PRAAx] le one b) (half : Γ ⊢[PRAAx] le b (two*a))
    (hd : Γ ⊢[PRAAx] le one den) (axis : Γ ⊢[PRAAx] tp ≐ tn)
    (weightClock : Γ ⊢[PRAAx] le (num 128*succ M) (unit K))
    (samples : Γ ⊢[PRAAx] le (num 384*succ M+one) (unit s))
    (hc : Γ ⊢[PRAAx] le (phaseClock s) c) (cyc : Γ ⊢[PRAAx] le (cycleSamplePrecision (num 5) s) c) :
    Γ ⊢[PRAAx] lower (shortPrefix (succ M*num 5) (num 5) o c K p a b tp tn den) one (num 128) :=
  lower_congr (FourResiduePrefix.prefix_eq 5 1 3 period (succ M) o c K p a b tp tn den ho hd axis).eqSymm (.eqRefl _) (.eqRefl _)
    (FourResidueCharacterMass.lower_at M K a b (num 5) one (num 3) o c s (Common.one_le_succ (num 4)) ho hb half (le_refl _) (le_succ_self two)
      weightClock samples hc cyc (cycle_at o c ho))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterAxis
