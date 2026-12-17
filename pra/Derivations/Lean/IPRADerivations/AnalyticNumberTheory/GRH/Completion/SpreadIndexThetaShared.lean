import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaPacket

/-! # Selected packets with a common action and projection

The supporting vector varies with the selected column. Collect these
vectors as columns of a single matrix. For each Weyl coordinate the
intermediate response values also form a matrix with one row per
group element. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P t r X d G i j u : PTm n}

def supportBody : PTm 3 :=
  let a := var 2
  cell (support (cell (fstT a) (sndT a) (var 1))) (var 0) zero

def supports (P t X r : PTm n) := table supportBody X r (pairT P t)

def responseBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  chain (cell (fstT a) (sndT a) (var 1)) (fstT b) (fstT (sndT b)) (var 0) (sndT (sndT b))

def responses (P t d G X r i : PTm n) :=
  table responseBody G r (pairT (pairT P t) (pairT d (pairT X i)))

def shared (P t r : PTm n) :=
  let a := cell (Syn.shift P) (Syn.shift t) zero
  let b := cell (Syn.shift P) (Syn.shift t) (var 0)
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    fstT b ≐ fstT a ⋏ group b ≐ group a)

ipra_subst supports
ipra_subst responses
ipra_subst shared [subst_cell,subst_group,Syn.subst_shift,Syn.shift_subst]

theorem supports_at (P t : PTm n) (hu : Γ ⊢[PRAAx] lt u X) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (supports P t X r) u j ≐ cell (support (cell P t j)) u zero := by
  refine (table_lookup supportBody X r (pairT P t) u j hu hj).eqTrans ?_
  ipra_eval [supportBody]

theorem responses_at (P t d X i : PTm n) (hu : Γ ⊢[PRAAx] lt u G) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (responses P t d G X r i) u j ≐ chain (cell P t j) d X u i := by
  refine (table_lookup responseBody G r (pairT (pairT P t) (pairT d (pairT X i))) u j hu hj).eqTrans ?_
  ipra_eval [responseBody]

theorem shared_at (src : Γ ⊢[PRAAx] shared P t r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] fstT (cell P t j) ≐ fstT (cell P t zero) ⋏
      group (cell P t j) ≐ group (cell P t zero) := by
  ipra_elim src at j with [hj] using [shared,subst_cell,subst_group]

theorem common_response (u : PTm n) (src : Γ ⊢[PRAAx] shared P t r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] response (cell P t j) u ≐ response (cell P t zero) u :=
  entry_congr (shared_at src hj).andE₁ (.eqRefl _)

#print axioms supports_at
#print axioms responses_at
#print axioms common_response

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial
