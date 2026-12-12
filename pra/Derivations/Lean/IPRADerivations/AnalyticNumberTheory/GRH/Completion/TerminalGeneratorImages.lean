import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorBounds
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeSeparationReciprocal
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SpecializeTactic

/-! Form one generator image per labelled embedding.
X contains a tuple of generator observations in each row. F records
the first distinguishing coordinate of each pair of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorImages

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalSeparatedDeflation (separation separationFrom)
open GaussianRationalSyntheticDivision (qsub_congr)
open TerminalGeneratorRadix (cap code first separated)
open TerminalGeneratorBounds (height)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  code (entry (fstT a) (var 0)) (sndT a) (fstT b) (sndT b)

def images (X m k R Q : PTm n) := sequence body m (pairT (pairT X k) (pairT R Q))

def caps (X m k R : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  cap (entry (Syn.shift X) (var 0)) (Syn.shift k) (Syn.shift R))

def pair (X F k Q i j : PTm n) :=
  lt (cell F j i) k ⋏ first (entry X j) (entry X i) (cell F j i) Q

def later (X F m k Q i : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  lt (Syn.shift i) (var 0) ⟶ pair (Syn.shift X) (Syn.shift F) (Syn.shift k)
    (Syn.shift Q) (Syn.shift i) (var 0))

def marks (X F m k Q : PTm n) := Fm.all (later (Syn.shift X) (Syn.shift F)
  (Syn.shift m) (Syn.shift k) (Syn.shift Q) (var 0))

ipra_subst images
ipra_subst caps [Syn.subst_shift,Syn.shift_subst]
ipra_subst pair
ipra_subst later [Syn.subst_shift,Syn.shift_subst]
ipra_subst marks [Syn.subst_shift,Syn.shift_subst]

theorem count (X m k R Q : PTm n) : Γ ⊢[PRAAx] length (images X m k R Q) ≐ m :=
  sequence_length _ _ _

theorem lookup (X m k R Q i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (images X m k R Q) i ≐ code (entry X i) k R Q := by
  refine (sequence_decode body (x := pairT (pairT X k) (pairT R Q)) hi).eqTrans ?_
  ipra_eval [body]

theorem size (X m k R Q i : PTm n) (h : Γ ⊢[PRAAx] caps X m k R)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (entry (images X m k R Q) i) (height k R Q) one := by
  ipra_specialize h at i as a with [hi] using [caps]
  exact GaussianRationalReciprocal.bound_congr (lookup X m k R Q i hi).eqSymm (.eqRefl _) (.eqRefl _)
    (TerminalGeneratorBounds.size _ _ _ _ a)

private theorem marked (X F m k Q i j : PTm n) (h : Γ ⊢[PRAAx] marks X F m k Q)
    (hj : Γ ⊢[PRAAx] lt j m) (hij : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] pair X F k Q i j := by
  ipra_elims h at [i,j] with [hj,hij] using [marks,later,subst_pair]

theorem distinct (X F m k R Q : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] caps X m k R) (h : Γ ⊢[PRAAx] marks X F m k Q) :
    Γ ⊢[PRAAx] separation (images X m k R Q) Q := by
  unfold separation separationFrom
  ipra_enter [hj,hij] with [hR,hQ,hx,h] using [subst_images,subst_caps,subst_marks]
  ipra_scope [i,j] sh Δ shifting [X,F,m,k,R,Q]
  have h' := lt_congr (.eqRefl _) (count X' m' k' R' Q') hj
  have hi := le_trans hij (le_of_lt h')
  ipra_specialize hx at i as a with [hi] using [caps]
  ipra_specialize hx at j as b with [h'] using [caps]
  have e := marked X' F' m' k' Q' i j h h' hij
  exact lower_congr (qsub_congr (lookup X' m' k' R' Q' j h').eqSymm
    (lookup X' m' k' R' Q' i hi).eqSymm) (.eqRefl _) (.eqRefl _)
      (separated _ _ _ _ _ _ hR hQ b a e.andE₁ e.andE₂)

#print axioms size
#print axioms distinct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorImages
