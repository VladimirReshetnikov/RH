import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexStackChange

/-! Use the intermediate crossed Gram matrix with just the left
stack changed. This gives the forward identity directly from the
two rectangular coordinate comparisons and the scalar factors. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarOne)
open TerminalCorrectedGram (Data)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (compose refl)
open TerminalLocalRemainder (iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem combine {F X Y T J W m : PTm n}
    (a : Γ ⊢[PRAAx] paired F J X T m)
    (b : Γ ⊢[PRAAx] paired F W J Y m) :
    Γ ⊢[PRAAx] forward F X Y T W m := by
  unfold paired at a b
  have t := TerminalIndexedMatrix.trans b (commute F J Y m)
  have e := compose (refl (Γ := Γ) (action F Y m) m) a
  exact TerminalIndexedMatrix.trans t e

theorem forward_of_stacks (a : Data n) (P Q L R C g D h : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (l : Γ ⊢[PRAAx] leftChange P L a.entryDegree a.rowCount a.columnCount C g)
    (r : Γ ⊢[PRAAx] rightChange Q R a.entryDegree a.rowCount a.columnCount D h) :
    Γ ⊢[PRAAx] forward a.F (det a a.columnCount C g) (det a a.columnCount D h)
      (changed a P Q).D (changed a L R).D a.degree := by
  have e := left_tables P Q L a.entryDegree a.rowCount a.columnCount C g l
  have f := right_tables L Q R a.entryDegree a.rowCount a.columnCount D h r
  have x := paired_of_tables a.modulus a.degree _ _ _ _ _ _ _ hm e
  have y := paired_of_tables a.modulus a.degree _ _ _ _ _ _ _ hm f
  exact combine x y

theorem identity_of_stacks (a : Data n) (k P Q L R A d B e C g D h U V : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (vol : Γ ⊢[PRAAx] paired a.F (changed a P Q).D a.D a.Z a.degree)
    (gamma : Γ ⊢[PRAAx] paired a.F a.G U V a.degree)
    (left : Γ ⊢[PRAAx] paired a.F (det a a.columnCount C g) (det a k A d)
      (iterate a.F U a.degree scalarOne (a.auxiliary k)) a.degree)
    (right : Γ ⊢[PRAAx] paired a.F (det a a.columnCount D h) (det a k B e)
      (iterate a.F V a.degree scalarOne (a.auxiliary k)) a.degree)
    (l : Γ ⊢[PRAAx] leftChange P L a.entryDegree a.rowCount a.columnCount C g)
    (r : Γ ⊢[PRAAx] rightChange Q R a.entryDegree a.rowCount a.columnCount D h) :
    Γ ⊢[PRAAx] identity a k L R A d B e :=
  identity_of_blocks a k L R A d B e _ _ U V _ hm vol gamma left right
    (forward_of_stacks a P Q L R C g D h hm l r)

#print axioms forward_of_stacks
#print axioms identity_of_stacks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
