import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumn
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisHead

/-! One full period of the literal sampled Dirichlet series modulo
three at a real rational argument. Only the second residue retains a
nontrivial character value, independent of the period. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeRealCharacterPeriod

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one eq_one_of_coprime_dvd)
open GeneratedExponentTables (count block)
open ChangedLevelCharacterSamples (sample)
open NonprincipalExponentCoefficient (valueRow subst_valueRow)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qadd qzero qmul qadd_canonical ofGaussian_canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right)
open GaussianDominantPairAlgebra (radiusPoint)
open ChangedLevelPrimePrefix (prefixData source_row)
open CorrectedCharacterWeightedTail (body)
open RawCharacterPrunedSampling (shortPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem three_pos : Γ ⊢[PRAAx] (num 3 : PTm n) ≐ succ (pred (num 3)) :=
  Common.pos_of_one_le (Common.one_le_succ two)

private theorem periodic (o c N r : PTm n) (h : Γ ⊢[PRAAx] rem N (num 3) ≐ rem r (num 3)) :
    Γ ⊢[PRAAx] sample (num 3) o c N ≐ sample (num 3) o c r := by
  let T := entry (block (num 3)) o
  change Γ ⊢[PRAAx] valueRow (sndT T) (fstT T) c (rem N (num 3)) ≐
    valueRow (sndT T) (fstT T) c (rem r (num 3))
  ipra_congr (valueRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl (sndT T),.eqRefl (fstT T),.eqRefl c,h] using [subst_valueRow]

private theorem residue {i r M : PTm n} (h : Γ ⊢[PRAAx] i ≐ num 3*M+r)
    (hr : Γ ⊢[PRAAx] lt r (num 3)) : Γ ⊢[PRAAx] rem i (num 3) ≐ r :=
  (div_mod_unique_at three_pos h hr).andE₂

private theorem same_residue {i r M : PTm n} (h : Γ ⊢[PRAAx] i ≐ num 3*M+r)
    (hr : Γ ⊢[PRAAx] lt r (num 3)) : Γ ⊢[PRAAx] rem i (num 3) ≐ rem r (num 3) :=
  (residue h hr).eqTrans (residue (M := zero) (by ipra_ring) hr).eqSymm

private theorem row (o c K p a b tp tn den i : PTm n)
    (hd : Γ ⊢[PRAAx] le one den) (height : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] inst2 body i (prefixData (num 3) o c K p a b tp tn den) ≐
      qmul (sample (num 3) o c (succ i)) (radiusPoint (rootWeight K a b (succ i)) (unit K)) :=
  (source_row _ _ _ _ _ _ _ _ _ _ _ three_pos).eqTrans
    (qmul_congr (.eqRefl _) (PrincipalRealAxisHead.real_weight K p a b tp tn den (succ i) hd height))

private theorem weight_congr (K a b : PTm n) {i r : PTm n} (h : Γ ⊢[PRAAx] i ≐ r) :
    Γ ⊢[PRAAx] rootWeight K a b i ≐ rootWeight K a b r := by
  ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl K,.eqRefl a,.eqRefl b,h] using [subst_rootWeight]

/-- The next three terms consist exactly of the positive identity
residue and the same second coefficient at each period. -/
theorem block_step (M o c K p a b tp tn den : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num 3)))
    (hd : Γ ⊢[PRAAx] le one den) (height : Γ ⊢[PRAAx] tp ≐ tn) :
    let readHead (N : PTm n) := shortPrefix N (num 3) o c K p a b tp tn den
    let R (x : PTm n) := radiusPoint (rootWeight K a b x) (unit K)
    Γ ⊢[PRAAx] readHead (succ M*num 3) ≐ qadd (qadd (readHead (M*num 3)) (R (M*num 3+one)))
      (qmul (sample (num 3) o c two) (R (M*num 3+two))) := by
  intro readHead R
  let B := M*num 3
  let x := prefixData (num 3) o c K p a b tp tn den
  let P (i : PTm n) := GaussianRationalFiniteSum.sum body i x
  have posD := unit_positive (Γ := Γ) K
  have h₁ : Γ ⊢[PRAAx] lt one (num 3 : PTm n) := le_succ_self two
  have h₂ : Γ ⊢[PRAAx] lt two (num 3 : PTm n) := le_refl _
  have oneRead := RetainedCharacterColumn.sample_at_identity_residue (num 3) o c (succ B) three_pos ho
    (same_residue (M := M) (by dsimp only [B]; ipra_ring) h₁)
  have twoRead := periodic o c (succ (succ B)) two
    (same_residue (M := M) (by dsimp only [B]; ipra_ring) h₂)
  have dvdEnd : Γ ⊢[PRAAx] dvd (num 3) (succ (succ (succ B))) :=
    residue (M := succ M) (by dsimp only [B]; ipra_ring) (Common.one_le_succ two)
  have nonunit : Γ ⊢[PRAAx] neg (gcd (succ (succ (succ B))) (num 3) ≐ one) := by
    refine .impI ?_
    have e := eq_one_of_coprime_dvd three_pos (gcd_comm_one three_pos Prf.hyp0) dvdEnd.wk
    exact lt_irrefl one _ (lt_congr (.eqRefl _) e h₁.wk)
  have zeroRead := RetainedCharacterColumn.sample_at_nonunit (num 3) o c (succ (succ (succ B))) three_pos ho nonunit
  have r₁ := (row o c K p a b tp tn den B hd height).eqTrans ((qmul_congr oneRead (.eqRefl _)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ (ofGaussian_canonical _ _ posD))))
  have r₂ := (row o c K p a b tp tn den (succ B) hd height).eqTrans (qmul_congr twoRead (.eqRefl _))
  have r₃ := (row o c K p a b tp tn den (succ (succ B)) hd height).eqTrans
    ((qmul_congr zeroRead (.eqRefl _)).eqTrans (qmul_zero_left _))
  have start : Γ ⊢[PRAAx] readHead (succ M*num 3) ≐ P (succ (succ (succ B))) :=
    GaussianRationalFiniteSum.sum_index_congr body (by dsimp only [B]; ipra_ring) (.eqRefl _)
  have e1 := (GaussianRationalFiniteSum.sum_succ body B x).eqTrans (qadd_congr (.eqRefl _) r₁)
  have e2 := (GaussianRationalFiniteSum.sum_succ body (succ B) x).eqTrans (qadd_congr e1 r₂)
  have e3 := (GaussianRationalFiniteSum.sum_succ body (succ (succ B)) x).eqTrans
    ((qadd_congr e2 r₃).eqTrans (qadd_zero_right _ (qadd_canonical _ _)))
  exact start.eqTrans (e3.eqTrans (qadd_congr (qadd_congr (.eqRefl _)
    (GaussianDominantPairAlgebra.radius_congr (weight_congr K a b (by dsimp only [B]; ipra_ring)) (.eqRefl _)))
    (qmul_congr (.eqRefl _) (GaussianDominantPairAlgebra.radius_congr
      (weight_congr K a b (by dsimp only [B]; ipra_ring)) (.eqRefl _)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeRealCharacterPeriod
