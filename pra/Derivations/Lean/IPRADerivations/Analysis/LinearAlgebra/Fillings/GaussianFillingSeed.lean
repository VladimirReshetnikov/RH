import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExtension
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIdentityInputs
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIsometry

/-! # A unit column indexed by the increasing fillings of a diagram

An increasing filling extends the sole filling of the empty diagram. Applying
the inclusion isometry to this singleton requires no lookup of its rank.
The initial rows give a canonical choice when each column height fits. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.BoundedReflection (all_fail sgB)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_zero rank_succ)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open GaussianFillingExtension (fits subst_fits fits_at initial_increasing)
open GaussianInitialSelectors (initialRows subst_initialRows initial_in)
open GaussianRationalTupleExpansion (tupleData)
open SpreadCodedMatrixAlgebra (matId subst_matId)
open SpreadOrthogonalProjector (gram subst_gram)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid increasingFilling
  subst_increasingFilling increasingFillings subst_increasingFillings copiesColumns)
open TerminalFillingMinorAction (subst_selectionIn)
open TerminalFillingProductAction (fillingValid fillingRadix height subst_height subst_dimension
  retainedFillingCount subst_retainedFillingCount)
open TerminalRowIncreasing (subst_increasingRows)
open private wordMask word_mask_at retainedChoice from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingProductAction

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d P i : PTm n}

/-- The length-zero word is retained and is the only word of that length. -/
theorem empty_rows (F : PTm n) :
    Γ ⊢[PRAAx] retainedFillingCount F zero ≐ one := by
  let m := fillingRadix F zero
  let x := tupleData m zero F
  have h : Γ ⊢[PRAAx] neg (inst2 wordMask zero x ≐ zero) := by
    refine .impI ?_
    have off := (word_mask_at (Γ := (inst2 wordMask zero x ≐ zero) :: Γ)
      F zero m zero).eqSymm.eqTrans Prf.hyp0
    unfold retainedChoice at off
    exact lt_zero_absurd _ (all_fail _ off).andE₁
  refine (congrAp2 (sumF (sgB wordMask)) (pw_zero m) (.eqRefl x)).eqTrans ?_
  exact (rank_succ wordMask zero x).eqTrans
    ((congrAdd (rank_zero wordMask x) (sg_of_ne h)).eqTrans (zero_add _))

def seedAt (D d P : PTm n) :=
  matrix D (identityInputs D d) d (increasingFillings D d) (sequence (var 1) one P)
    (retainedFillingCount D d) one

ipra_subst seedAt

private theorem seed_extensions (hp : Γ ⊢[PRAAx] diagramRowValid D P d)
    (hi : Γ ⊢[PRAAx] increasingFilling D P d) :
    Γ ⊢[PRAAx] extensions zero zero zero zero D d (sequence (var 1) one P) := by
  unfold extensions
  ipra_enter [hj] with [hp,hi] using [subst_retainedFillingCount,subst_sequence,
    subst_diagramRowValid,subst_increasingFilling]
  ipra_scope j sh Δ shifting [P]
  have read : Δ ⊢[PRAAx] entry (sequence (var 1) one P') j ≐ P' :=
    sequence_decode (var 1) (lt_congr (.eqRefl _) (empty_rows zero) hj)
  ipra_rw [← read] at hp using [subst_diagramRowValid]
  ipra_rw [← read] at hi using [subst_increasingFilling]
  refine .andI hp (.andI hi ?_)
  unfold copiesColumns
  ipra_enter [active]
  exact lt_zero_absurd _ active.andE₁

theorem seedAt_gram (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hi : Γ ⊢[PRAAx] increasingFilling D P d) :
    Γ ⊢[PRAAx] gram (seedAt D d P) (retainedFillingCount D d) one ≐ matId one := by
  have h := inclusion_gram hd (seed_extensions hp hi) (identityInputs_unitary D d)
  unfold inclusion at h
  ipra_rw [empty_rows zero] at h using [subst_matrix,subst_gram,subst_matId]
  exact h

private def initialBody : PTm 2 := initialRows (height (entry (var 1) (var 0)))

def initialFilling (D d : PTm n) := sequence initialBody d D

def seed (D d : PTm n) := seedAt D d (initialFilling D d)

ipra_subst [initialFilling,seed]

theorem initialFilling_at (D : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (initialFilling D d) i ≐ initialRows (height (entry D i)) := by
  ipra_seq hi [initialBody,subst_initialRows,subst_height,subst_entry]

theorem initialFilling_valid (fit : Γ ⊢[PRAAx] fits D d) :
    Γ ⊢[PRAAx] diagramRowValid D (initialFilling D d) d := by
  unfold diagramRowValid
  ipra_enter [hk] with [fit] using [subst_fits,subst_initialFilling,subst_height,
    subst_dimension,subst_selectionIn,subst_entry]
  ipra_rw [initialFilling_at _ hk] using [subst_selectionIn]
  exact initial_in _ _ (fits_at fit hk)

theorem initialFilling_increasing (D d : PTm n) :
    Γ ⊢[PRAAx] increasingFilling D (initialFilling D d) d := by
  unfold increasingFilling
  ipra_enter [hk] using [subst_initialFilling,subst_height,subst_increasingRows,subst_entry]
  ipra_rw [initialFilling_at _ hk] using [subst_increasingRows]
  exact initial_increasing _

theorem seed_gram (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d) :
    Γ ⊢[PRAAx] gram (seed D d) (retainedFillingCount D d) one ≐ matId one :=
  seedAt_gram hd (initialFilling_valid fit) (initialFilling_increasing D d)

#print axioms empty_rows
#print axioms subst_seedAt
#print axioms seedAt_gram
#print axioms subst_initialFilling
#print axioms subst_seed
#print axioms initialFilling_at
#print axioms initialFilling_valid
#print axioms initialFilling_increasing
#print axioms seed_gram

end LeanProofs.IPRA.Analysis.GaussianFillingAction
