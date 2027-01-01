import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialMinor
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalCurveFibers

/-! # Support of the initial filling column

Only entries below the height of each column matter. Two fillings
selecting these initial rows have identity minor product one, so at
most one retained ordinal can select them. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (entriesEqual)
open GaussianFillingExtension (fits subst_fits)
open GaussianInitialMinor (initialColumns subst_initialColumns)
open GaussianInitialSelectors (initial_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalLagrangeCardinals (delta_unequal)
open GaussianRationalProductAlgebra (product_one_of_terms)
open GaussianRationalSyntheticDivision (qone)
open TerminalFillingDiagramRows (decodedFilling subst_decodedFilling decoded_valid
  increasingFillings increasing_filling_at diagramHeights subst_diagramHeights height_at
  increasingFilling subst_increasingFilling increasing_filling_column decoded_increasing_filling
  differentAt identity_filling_zero decoded_identity_delta)
open TerminalFillingIdentityMinor (identity_minor_one)
open TerminalFillingProductAction (fillingValid subst_fillingValid height subst_height
  retainedFillingCount subst_retainedFillingCount)
open TerminalWeylCoefficientSplit (identityFilling identity_filling_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D P Q d i j k l : PTm n}

def initialSelectors (D P d : PTm n) := Fm.all (lt (var 0) (Syn.shift d) ⟶
  initialColumns (entry (Syn.shift P) (var 0)) (height (entry (Syn.shift D) (var 0))))

def initialAt (D d i : PTm n) := initialSelectors D (decodedFilling D d i) d

ipra_subst initialSelectors [subst_initialColumns,subst_entry,subst_height]
ipra_subst initialAt [subst_initialSelectors,subst_decodedFilling]

theorem initialSelectors_column (h : Γ ⊢[PRAAx] initialSelectors D P d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] initialColumns (entry P k) (height (entry D k)) := by
  ipra_elim h at k with [hk] using [initialSelectors,subst_initialColumns,subst_entry,subst_height]

theorem initialSelectors_at (h : Γ ⊢[PRAAx] initialSelectors D P d)
    (hk : Γ ⊢[PRAAx] lt k d) (hl : Γ ⊢[PRAAx] lt l (height (entry D k))) :
    Γ ⊢[PRAAx] entry (entry P k) l ≐ l :=
  GaussianInitialMinor.initial_at _ _ _ (initialSelectors_column h hk) hl

theorem initialAt_at (h : Γ ⊢[PRAAx] initialAt D d i)
    (hk : Γ ⊢[PRAAx] lt k d) (hl : Γ ⊢[PRAAx] lt l (height (entry D k))) :
    Γ ⊢[PRAAx] entry (entry (decodedFilling D d i) k) l ≐ l := initialSelectors_at h hk hl

theorem initialFilling_selectors (D d : PTm n) :
    Γ ⊢[PRAAx] initialSelectors D (initialFilling D d) d := by
  unfold initialSelectors initialColumns
  ipra_enter [hk,hl] using [subst_entry,subst_initialFilling,subst_height]
  ipra_rw [initialFilling_at _ hk] using [subst_entry]
  exact initial_at _ _ hl

theorem initial_identity (p : Γ ⊢[PRAAx] initialSelectors D P d)
    (q : Γ ⊢[PRAAx] initialSelectors D Q d) (inc : Γ ⊢[PRAAx] increasingFilling D P d) :
    Γ ⊢[PRAAx] identityFilling P Q (diagramHeights D d) d ≐ qone := by
  refine product_one_of_terms _ _ _ ?_
  ipra_enter [hk] with [p,q,inc] using [subst_initialSelectors,subst_increasingFilling,subst_diagramHeights]
  refine (identity_filling_body_at _ _ _ _).eqTrans ?_
  ipra_rw [height_at _ _ _ hk]
  refine identity_minor_one _ _ _ (increasing_filling_column inc hk) ?_
  unfold entriesEqual
  ipra_enter [hl] with [hk,p,q] using [subst_initialSelectors,subst_height,subst_entry]
  exact (initialSelectors_at p hk hl).eqTrans (initialSelectors_at q hk hl).eqSymm

theorem initialAt_unique (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d))
    (a : Γ ⊢[PRAAx] initialAt D d i) (b : Γ ⊢[PRAAx] initialAt D d j) :
    Γ ⊢[PRAAx] i ≐ j := by
  have unit := (initial_identity a b (decoded_increasing_filling hi)).eqSymm.eqTrans
    (decoded_identity_delta D d i j hi hj)
  exact .orE (eq_or_ne i j) Prf.hyp0 (.botE _
    (gaussian_one_nonzero.impE (unit.wk.eqTrans (delta_unequal _ _ Prf.hyp0))))

theorem seed_identity (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (seed D d) i zero ≐
      identityFilling (decodedFilling D d i) (initialFilling D d) (diagramHeights D d) d := by
  let Y := sequence (var 1) one (initialFilling D d)
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have first : Γ ⊢[PRAAx] entry Y zero ≐ initialFilling D d := sequence_decode (var 1) hz
  refine (matrix_at D (identityInputs D d) d (increasingFillings D d) Y hi hz).eqTrans ?_
  ipra_rw [increasing_filling_at D d i hi,first] using [subst_value]
  exact identity_value _ _ _ _ _ (identityInputs_identities D d)
    (decoded_valid D d i hd) (initialFilling_valid fit)

theorem seed_one (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (a : Γ ⊢[PRAAx] initialAt D d i) :
    Γ ⊢[PRAAx] cell (seed D d) i zero ≐ qone :=
  (seed_identity hd fit hi).eqTrans
    (initial_identity a (initialFilling_selectors D d) (decoded_increasing_filling hi))

theorem seed_zero_of_differentAt (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (diff : Γ ⊢[PRAAx] differentAt D (decodedFilling D d i) (initialFilling D d) d k l) :
    Γ ⊢[PRAAx] cell (seed D d) i zero ≐ qzero :=
  (seed_identity hd fit hi).eqTrans (identity_filling_zero
    (decoded_increasing_filling hi) (initialFilling_increasing D d) diff)

theorem seed_zero (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hk : Γ ⊢[PRAAx] lt k d) (hl : Γ ⊢[PRAAx] lt l (height (entry D k)))
    (ne : Γ ⊢[PRAAx] neg (entry (entry (decodedFilling D d i) k) l ≐ l)) :
    Γ ⊢[PRAAx] cell (seed D d) i zero ≐ qzero := by
  have e := initialSelectors_at (initialFilling_selectors D d) hk hl
  exact seed_zero_of_differentAt hd fit hi (k := k) (l := l)
    (.andI hk (.andI hl (.impI (ne.wk.impE (Prf.hyp0.eqTrans e.wk)))))

theorem initialAt_of_seed_ne_zero (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (nz : Γ ⊢[PRAAx] neg (cell (seed D d) i zero ≐ qzero)) : Γ ⊢[PRAAx] initialAt D d i := by
  unfold initialAt initialSelectors initialColumns
  ipra_enter [hk,hl] with [hd,fit,hi,nz] using [subst_fillingValid,subst_fits,subst_retainedFillingCount,
    subst_cell,subst_seed,subst_qzero,subst_decodedFilling,subst_height,subst_entry]
  ipra_scope [k,l] sh Δ shifting [D,d,i]
  refine .orE (eq_or_ne (entry (entry (decodedFilling D' d' i') k) l) l) Prf.hyp0 ?_
  exact .botE _ (nz.wk.impE (seed_zero hd.wk fit.wk hi.wk hk.wk hl.wk Prf.hyp0))

#print axioms subst_initialSelectors
#print axioms subst_initialAt
#print axioms initialSelectors_column
#print axioms initialSelectors_at
#print axioms initialAt_at
#print axioms initialFilling_selectors
#print axioms initial_identity
#print axioms initialAt_unique
#print axioms seed_identity
#print axioms seed_one
#print axioms seed_zero_of_differentAt
#print axioms seed_zero
#print axioms initialAt_of_seed_ne_zero

end LeanProofs.IPRA.Analysis.GaussianFillingAction
