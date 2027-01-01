import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryDictionary

/-! # The translated dictionary always passes the constant-column check

Test the index of the translated group element once. On a hit all
coordinates are read from the chosen generator, and otherwise all
coordinates use the zero entry. No bound on the chosen class is
needed for this estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.SequenceRowMajor (indicatorRows_hit indicatorRows_miss)
open GaussianPolynomialDeterminantTerms (cell)
open OrdinaryInvolutionQueryRule (Request)
open PrincipalSlots (groupSize)
open RationalArithmetic (select_zero select_one)
open TerminalLatticeSample (polynomial subst_polynomial)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (u : ColumnChoices) (q : Request)

theorem code_at (b r F J : PTm 1) (d : TraceData 1) (y : PoolSide)
    (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (classes : d.classes = rowCount b (var 0))
    {h j : PTm 1} (hh : lt h d.classes ∈ theory M z) (hj : lt j d.columns ∈ theory M z)
    (ha : le r j ∈ theory M z) :
    ((u.install q b r d y).withScalar q F J d.degree).codeAt q d M z h j
      (entry (u.picks q d.columns) j)
      (classMask b (var 0) (u.translations d.columns) h j (entry u.classes j)) (var 0) := by
  let L := u.translations d.columns
  let C := liftCount b (var 0)
  let H := length y.values
  let Y := u.install q b r d y
  let Z := Y.withScalar q F J d.degree
  rw [classes] at hh
  have hs := u.translation_lt hx hj
  let a := entry u.classes j
  unfold PoolSide.codeAt
  intro S t D n G read τ ht
  let i := responseClass b (var 0) b L h j τ
  have hi := hx.response_class_lt cover hh hs ht
  have flag := classMask_at L a hx hh hs ht
  rcases mem_or_iff.mp (of_derivation (M := M) (x := z) .nil (eq_or_ne i a)) with hit | miss
  · right
    refine ⟨?_,?_⟩
    · ipra_derive [flag,hit]
      exact flag.eqTrans (select_one _ _ _ (eqb_of_eq hit))
    intro l hl
    have address := u.direct_address q b r d y h j τ l hx hh hj ha ht
    ipra_derive [address,hj,ha,hi,hl,hit]
    have code := address.eqTrans
      (indicatorRows_hit u.addresses u.classes r d.columns C d.coordinates H j i l hj ha hi hl hit)
    change _ ⊢[PRAAx] polynomial Z.values (cell (fstT (cell Y.responses h j)) τ l) ≐ _
    ipra_rw [code] using [subst_polynomial]
    exact u.installed_entry q b r F J d y hj hl
  · left
    refine ⟨?_,?_⟩
    · ipra_derive [flag,miss]
      exact flag.eqTrans (select_zero _ _ _ (eqb_of_ne miss))
    intro l hl
    have address := u.direct_address q b r d y h j τ l hx hh hj ha ht
    ipra_derive [address,hj,ha,hi,hl,miss]
    have code := address.eqTrans
      (indicatorRows_miss u.addresses u.classes r d.columns C d.coordinates H j i l hj ha hi hl miss)
    change _ ⊢[PRAAx] polynomial Z.values (cell (fstT (cell Y.responses h j)) τ l) ≐ _
    ipra_rw [code] using [subst_polynomial]
    exact u.installed_zero q b r F J d y

theorem constant_codes (b r F J : PTm 1) (d : TraceData 1) (y : PoolSide)
    (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (classes : d.classes = rowCount b (var 0)) :
    ((u.install q b r d y).withScalar q F J d.degree).constantCodes q d r M z := by
  unfold PoolSide.constantCodes
  intro S t D n h j hh hj ha
  refine ⟨_,_,_,?_,u.code_at q b r F J d y hx cover classes hh hj ha⟩
  ipra_derive [hj]
  exact u.pick_lt q hj

#print axioms code_at
#print axioms constant_codes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
