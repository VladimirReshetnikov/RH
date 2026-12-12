import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossStack
import IPRADerivations.Core.EvalTactics

/-! Polynomial form of the two sums in a projected theta coordinate.
One packet contains a list of translated response matrices, a support
weight column and a group coefficient column. The first two have degree
at most d, and the last admits degree d+d. We retain the products before
reduction so their values agree even away from the primitive element. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open TerminalCrossPolynomial (dot evaluation value)
open TerminalCrossStack (adjoint at_adjoint rows at_row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The response at group element t has support points as rows and
Weyl coordinates as columns. -/
def response (A t : PTm n) := entry (fstT A) t
def support (A : PTm n) := fstT (sndT A)
def group (A : PTm n) := sndT (sndT A)

def chain (A d X t i : PTm n) := dot (response A t) (support A) d i zero X

def chainBody : PTm 3 :=
  chain (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def chains (A d N G X : PTm n) := table chainBody G N (pairT A (pairT d X))

def coordinate (A d N G X i : PTm n) := dot (chains A d N G X) (group A) (d+d) i zero G

def degree (d : PTm n) := (d+d)+(d+d)

ipra_subst response
ipra_subst support
ipra_subst group
ipra_subst chain
ipra_subst chains
ipra_subst coordinate
ipra_subst degree

/-- The adjoint of the conjugated evaluation table reads the ordinary
transpose of the sample values. -/
def translate (A d N X z t : PTm n) :=
  rightMap (adjoint (response A t) d X N z) (rows false (support A) d X one z) N X one

def translateBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  cell (translate (fstT a) (sndT a) (fstT b) (fstT (sndT b)) (sndT (sndT b)) (var 1)) (var 0) zero

def inputs (A d N G X z : PTm n) :=
  table translateBody N G (pairT (pairT A d) (pairT N (pairT X z)))

def weights (A d G z : PTm n) := rows false (group A) (d+d) G one z

ipra_subst translate
ipra_subst inputs
ipra_subst weights

theorem at_chain (A d N G X t i : PTm n) (ht : Γ ⊢[PRAAx] lt t G) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (chains A d N G X) t i ≐ chain A d X t i := by
  refine (table_lookup chainBody G N (pairT A (pairT d X)) t i ht hi).eqTrans ?_
  ipra_eval [chainBody]

theorem at_translate (A d N X z t i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] value (chain A d X t i) (d+d) z ≐ cell (translate A d N X z t) i zero := by
  refine Prf.eqTrans ?_ (right_map_cell _ _ N X one i zero hi (le_refl one)).eqSymm
  refine evaluation _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hx] with [hi]
  exact .andI (at_adjoint _ _ _ _ _ _ _ hi hx) (at_row false _ _ _ _ _ _ _ hx (le_refl _))

theorem at_input (A d N G X z i t : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] cell (inputs A d N G X z) i t ≐
      value (cell (chains A d N G X) t i) (d+d) z := by
  refine (table_lookup translateBody N G (pairT (pairT A d) (pairT N (pairT X z))) i t hi ht).eqTrans ?_
  refine Prf.eqTrans ?_ ((TerminalCrossPolynomial.congr (at_chain A d N G X t i ht hi)).eqTrans
    (at_translate A d N X z t i hi)).eqSymm
  ipra_eval [translateBody]

theorem at_coordinate (A d N G X z i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] value (coordinate A d N G X i) (degree d) z ≐
      cell (rightMap (inputs A d N G X z) (weights A d G z) N G one) i zero := by
  refine Prf.eqTrans ?_ (right_map_cell _ _ N G one i zero hi (le_refl one)).eqSymm
  refine evaluation _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [ht] with [hi]
  exact .andI (at_input _ _ _ _ _ _ _ _ hi ht) (at_row false _ _ _ _ _ _ _ ht (le_refl _))

#print axioms at_translate
#print axioms at_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial
