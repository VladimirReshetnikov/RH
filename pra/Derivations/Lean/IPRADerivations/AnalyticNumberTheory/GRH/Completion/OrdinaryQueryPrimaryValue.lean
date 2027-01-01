import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimaryAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTranslatedValues

/-! # A primary table independent of the supplementary pivots

The primary table samples just the original signed list. Its width is
the selected rank. Reading one of its addresses in the extended table
gives the same polynomial, hence the same value at every mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 70000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.SequenceRowMajor (prefixAddresses)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianScalarColumnSelection (cell_congr)
open OrdinaryInvolutionQueryRule (Request)
open PrincipalSlots (groupSize)
open TerminalLatticeSample (responseTable responseTable_selected pool polynomial subst_polynomial
  matrix_at pool_at samples subst_samples limit)
open TerminalThetaPolynomial (response)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} {b h j r t a l : PTm 1}

private theorem selected_sample {n : ℕ} {Γ : List (Fm PTm n)} {h j r t a l c G k X N : PTm n}
    (F m L μ P : PTm n) (hh : Γ ⊢[PRAAx] lt h c) (hj : Γ ⊢[PRAAx] lt j k)
    (sel : Γ ⊢[PRAAx] lt j r) (ht : Γ ⊢[PRAAx] lt t G)
    (ha : Γ ⊢[PRAAx] lt a X) (hl : Γ ⊢[PRAAx] lt l N) :
    let R := responseTable (pool F m L μ) P c N k G X r
    Γ ⊢[PRAAx] cell (entry (cell R h j) t) a l ≐
      samples F (polynomial L (cell (response (cell P h j) t) a l)) m μ := by
  intro R
  let W := pool F m L μ
  exact (cell_congr (responseTable_selected W P N X hh hj sel ht) (.eqRefl _) (.eqRefl _)).eqTrans
    ((matrix_at W _ X N a l ha hl).eqTrans (pool_at _ _ _ _ _))

private theorem sample_eq {n : ℕ} {Γ : List (Fm PTm n)} {L L' a b x : PTm n} (F m μ : PTm n)
    (left : Γ ⊢[PRAAx] a ≐ x) (right : Γ ⊢[PRAAx] b ≐ x)
    (e : Γ ⊢[PRAAx] polynomial L x ≐ polynomial L' x) :
    Γ ⊢[PRAAx] samples F (polynomial L a) m μ ≐ samples F (polynomial L' b) m μ := by
  ipra_rw [left,right,e] using [subst_samples,subst_polynomial]

variable (u : ColumnChoices) (q : Request)

def primaryAddresses (b r : PTm 1) (d : TraceData 1) :=
  let U := prefixAddresses u.addresses r (liftCount b (var 0)) d.support d.coordinates
  responseAddresses b (var 0) b (u.translations d.columns) U r

def primaryTable (b r F J μ : PTm 1) (d : TraceData 1) (y : PoolSide) :=
  ofPool (var 0) {d with columns := r} r F μ (y.signedValues q F J d.degree) y.weights
    (u.primaryAddresses b r d) y.support (limit F d.degree y.weights)

def inRange (b r : PTm 1) (d : TraceData 1) (y : PoolSide) (M : PRAModel) (z : M.V) :=
  ∀ j h t a l, lt j r ∈ theory M z → lt h (rowCount b (var 0)) ∈ theory M z →
    lt t (groupSize (var 0)) ∈ theory M z → lt a d.support ∈ theory M z → lt l d.coordinates ∈ theory M z →
    let c := responseClass b (var 0) b (u.translations d.columns) h j t
    lt (entry (entry (entry u.addresses j) c) a * d.coordinates + l) (length y.values) ∈ theory M z

theorem primary_value (A B v m F J μ : PTm 1) (d : TraceData 1) (y : PoolSide)
    (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (classes : d.classes = rowCount b (var 0)) (range : u.inRange b r d y M z)
    (hh : lt h d.classes ∈ theory M z) (hv : lt j v ∈ theory M z)
    (hj : lt j d.columns ∈ theory M z) (sel : lt j r ∈ theory M z)
    (ht : lt t (groupSize (var 0)) ∈ theory M z) (ha : lt a d.support ∈ theory M z)
    (hl : lt l d.coordinates ∈ theory M z) :
    let p := u.pivots q b A B v m r
    let Y := (p.install q b r d y).withScalar q F J d.degree
    let R := (Y.table d r F μ).responses
    let R' := (u.primaryTable q b r F J μ d y).responses
    (cell (entry (cell R h j) t) a l ≐ cell (entry (cell R' h j) t) a l) ∈ theory M z := by
  intro p Y R R'
  let L := u.translations d.columns
  let c := responseClass b (var 0) b L h j t
  let index := entry (entry (entry u.addresses j) c) a * d.coordinates + l
  have hc := hh
  rw [classes] at hc
  have hs := u.translation_lt hx hj
  have fit := range j h t a l sel hc ht ha hl
  have left := u.pivot_address q A B v m d y hx cover hc hv hj sel ht ha hl
  have right := primary_address L u.addresses d.coordinates d.support hx cover hc sel sel hs ht ha hl
  ipra_derive [hh,hj,sel,ht,ha,hl,fit,left,right]
  have eq := (p.install q b r d y).selected_polynomial q F J d.degree index fit
  refine (selected_sample F d.degree Y.values μ Y.responses hh hj sel ht ha hl).eqTrans
    (Prf.eqTrans ?_ (selected_sample F d.degree (y.signedValues q F J d.degree) μ
      (u.primaryAddresses b r d) hh sel sel ht ha hl).eqSymm)
  exact sample_eq F d.degree μ left right eq

#print axioms primary_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
