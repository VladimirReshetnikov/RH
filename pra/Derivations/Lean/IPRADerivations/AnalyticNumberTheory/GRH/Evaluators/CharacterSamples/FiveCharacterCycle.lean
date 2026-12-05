import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourResidueAxisMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharacterMeanZeroTable
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumn
import IPRADerivations.Foundations.NumeralPrimes

/-! Read the complete five-entry generated character table in its original
row order. The nonunit at zero drops out and the identity row equals one. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterCycle
open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (count block)
open ChangedLevelCharacterSamples (sample)
open NonprincipalExponentCoefficient (valueTable valueTable_entry valueRow subst_valueRow)
open RetainedCharacterCycle (cycleSum)
open GaussianRationalHorner (qzero qadd)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qadd_congr qzero_add)
open GaussianRationalFiniteSum (sum sum_succ sum_singleton)
open CharacterMeanZeroTable (rowBody row_body_at)
open FourResidueAxisMargin (cycle)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem readback (o c : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num 5))) :
    let q : PTm n := num 5
    let T := entry (block q) o
    let z := sample q o c
    Γ ⊢[PRAAx] cycleSum (sndT T) q (fstT T) c ≐ cycle (z (num 2)) (z (num 3)) (z (num 4)) := by
  intro q T z
  let C := sndT T
  let h := fstT T
  let V := valueTable C q h c
  have pos : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_of_one_le (Common.one_le_succ (num 4))
  have row (i : ℕ) (small : i<5) : Γ ⊢[PRAAx] inst2 rowBody (num i) V ≐ z (num i) := by
    let r : PTm n := num i
    have hi : Γ ⊢[PRAAx] lt r q := Foundations.NumeralPrimes.num_lt small
    have reduction := (div_mod_unique_at (q := zero) pos (by ipra_ring : Γ ⊢[PRAAx] r ≐ q*zero+r) hi).andE₂
    have e : Γ ⊢[PRAAx] valueRow C h c r ≐ valueRow C h c (rem r q) := by
      ipra_congr (valueRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl C,.eqRefl h,.eqRefl c,reduction.eqSymm] using [subst_valueRow]
    rw [row_body_at]
    change Γ ⊢[PRAAx] entry V r ≐ valueRow C h c (rem r q)
    exact (valueTable_entry C q h c r hi).eqTrans e
  have absent : Γ ⊢[PRAAx] neg (gcd zero q ≐ one) := by
    refine .impI ?_
    have dvdq : Γ ⊢[PRAAx] dvd q (gcd zero q) := gcd_greatest_at (dvd_zero _) (dvd_self _)
    have e : (gcd zero q ≐ one) :: Γ ⊢[PRAAx] q ≐ one := LeanProofs.IPRA.DiophantineNumberTheory.Coprime.eq_one_of_dvd_one pos.wk (dvd_congr Prf.hyp0 dvdq.wk)
    exact lt_irrefl _ _ (lt_congr (.eqRefl one) e (Foundations.NumeralPrimes.num_lt (a := 1) (b := 5) (by decide)))
  have r0 := (row 0 (by decide)).eqTrans (RetainedCharacterColumn.sample_at_nonunit q o c zero pos ho absent)
  have r1 := (row 1 (by decide)).eqTrans (RetainedCharacterColumn.sample_at_identity_residue q o c one pos ho (.eqRefl _))
  have first := GaussianRationalFiniteSum.sum_singleton rowBody V r0 qzero_canonical
  have second := (GaussianRationalFiniteSum.sum_succ rowBody one V).eqTrans ((qadd_congr first r1).eqTrans (qzero_add qone qone_canonical))
  have third := (GaussianRationalFiniteSum.sum_succ rowBody (num 2) V).eqTrans (qadd_congr second (row 2 (by decide)))
  have fourth := (GaussianRationalFiniteSum.sum_succ rowBody (num 3) V).eqTrans (qadd_congr third (row 3 (by decide)))
  exact (GaussianRationalFiniteSum.sum_succ rowBody (num 4) V).eqTrans (qadd_congr fourth (row 4 (by decide)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterCycle
