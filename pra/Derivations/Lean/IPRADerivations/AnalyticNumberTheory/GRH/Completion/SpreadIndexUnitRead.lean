import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitPackets

/-! Read the response and group factors after both the bounded
dictionary and the actual sample pool have acted on the template. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarColumnSelection (cell_congr)
open TerminalGeneratorCoordinate (direct_term_at)
open TerminalThetaPolynomial (response group template_parts)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W B x X : PTm n}

def unitAttached (W B X p V j : PTm n) :=
  attached W (selected B (unitTemplate X p) one one X) V one one X j

ipra_subst unitAttached [subst_attached,subst_selected,subst_unitTemplate]

theorem unit_response_value (p V j : PTm n) (h : Γ ⊢[PRAAx] unitLookup W B)
    (hx : Γ ⊢[PRAAx] lt x X) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target (cell (response (unitAttached W B X p V j) zero) x zero) one zero ≐
      delta p x := by
  let U := selected B (unitTemplate X p) one one X
  have e := cell_congr (entry_congr (template_parts (Γ := Γ) U V X j).andE₁ (.eqRefl zero))
    (.eqRefl x) (.eqRefl zero)
  have v := (read_response B (unitTemplate X p) one one X zero x zero (le_refl _) hx (le_refl _)).eqTrans
    (get_congr B (unit_response p hx))
  exact (target_congr _ _ ((read_response W _ one one X zero x zero (le_refl _) hx (le_refl _)).eqTrans
    (get_congr W (e.eqTrans v)))).eqTrans (unit_delta _ _ h)

theorem unit_group_value (X p V j : PTm n) (h : Γ ⊢[PRAAx] unitLookup W B) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target (cell (group (unitAttached W B X p V j)) zero zero) one zero ≐ qone := by
  let U := selected B (unitTemplate X p) one one X
  have e := cell_congr (template_parts (Γ := Γ) U V X j).andE₂.andE₁ (.eqRefl zero) (.eqRefl zero)
  have v := (read_group (Γ := Γ) B (unitTemplate X p) one one X zero (le_refl _)).eqTrans
    (get_congr B (unit_group X p))
  exact (target_congr _ _ ((read_group W _ one one X zero (le_refl _)).eqTrans
    (get_congr W (e.eqTrans v)))).eqTrans h.andE₂

private theorem direct_cells (W U : PTm n) :
    let A := direct W U one one
    let c := fun z => cell z zero zero
    Γ ⊢[PRAAx] c (fstT A) ≐ get W (c (fstT U)) ⋏ c (sndT A) ≐ get W (c (sndT U)) := by
  intro A c
  refine .andI ((cell_congr (fst_pair _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_)
    ((cell_congr (snd_pair _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_)
  all_goals exact matrix_at _ _ _ _ _ _ (le_refl one) (le_refl one)

theorem unit_extra_value (X p j : PTm n) (h : Γ ⊢[PRAAx] unitLookup W B) :
    let A := direct W (direct B (unitExtra X p j) one one) one one
    Γ ⊢[PRAAx] TerminalGeneratorCoordinate.direct A one zero zero one ≐ delta p (X+j) := by
  intro A
  have d := direct_cells (Γ := Γ) B (unitExtra X p j)
  have e := direct_cells (Γ := Γ) W (direct B (unitExtra X p j) one one)
  have t := unit_extra (Γ := Γ) X p j
  have read := (target_congr one zero (e.andE₁.eqTrans (get_congr W
    (d.andE₁.eqTrans (get_congr B t.andE₁))))).eqTrans (unit_delta _ _ h)
  have weight := (target_congr one zero (e.andE₂.eqTrans (get_congr W
    (d.andE₂.eqTrans (get_congr B t.andE₂))))).eqTrans h.andE₂
  exact GaussianRationalFiniteSum.sum_singleton _ _ ((direct_term_at A one zero zero zero).eqTrans
    ((qmul_congr read weight).eqTrans (qmul_one_right _ (delta_canonical _ _)))) (delta_canonical _ _)

#print axioms unit_response_value
#print axioms unit_group_value
#print axioms unit_extra_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
