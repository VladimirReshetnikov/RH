import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitDot

/-! An upper bound on the source labels is also a degree bound on the entire
dot product. This vanishing is an equality of natural codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector coordinate_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (address subst_address address_lt volume subst_volume)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qmul subst_qmul)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at)
open HeckeColengthResidueAlgebra (product_congr)
open MinorSubst (powerSites subst_powerSites)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitDirections (E : PTm 2) (F m Y k x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    lt (inst2 E (var 0) (Syn.shift x)) (Syn.shift F) ⋏
    cell (Syn.shift Y) (Syn.shift k) (var 0) ≐
      coordinateVector (Syn.shift F) (inst2 E (var 0) (Syn.shift x)))
ipra_subst unitDirections [Syn.subst_shift,Syn.shift_subst]

def labelsBounded (E : PTm 2) (m x B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ le (inst2 E (var 0) (Syn.shift x)) (Syn.shift B))
ipra_subst labelsBounded [Syn.subst_shift,Syn.shift_subst]

theorem unit_dot_term_zero (p F S H Q b m d z Y s i k l a e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i b)
    (hl : Γ ⊢[PRAAx] lt l F) (ha : Γ ⊢[PRAAx] lt a m) (lower : Γ ⊢[PRAAx] lt e l)
    (row : Γ ⊢[PRAAx] cell Y k a ≐ coordinateVector F e) :
    Γ ⊢[PRAAx] inst2 dotBody a (unitArgs p F S H Q b m d z Y s i k l) ≐ zero := by
  unfold unitArgs
  refine (dot_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  refine (entry_congr (product_congr _ _ _ row (ReplaySource.vector_at _ _ _ _ _ _ ha))
    (.eqRefl _)).eqTrans ?_
  exact unit_absent _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs hi ha (lt_of_lt_of_le lower (le_of_lt hl)) _ hl
    (.impI ((Common.ne_of_lt lower).wk.impE Prf.hyp0.eqSymm))

theorem unit_dot_above (E : PTm 2) (p F S H Q b m d z Y s i k x B l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i b)
    (hl : Γ ⊢[PRAAx] lt l F) (rows : Γ ⊢[PRAAx] unitDirections E F m Y k x)
    (bound : Γ ⊢[PRAAx] labelsBounded E m x B) (high : Γ ⊢[PRAAx] lt B l) :
    Γ ⊢[PRAAx] entry (ReplaySource.dot p F S H Y (unitValues p F H Q b m d z) b m s i k) l ≐
      zero := by
  refine (unit_dot_remainder _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hl).eqTrans ?_
  refine (congrAp2 remF (sum_zero_of_bounded _ _ _ ?_) (.eqRefl _)).eqTrans (rem_zero _)
  ipra_enter [ha] with [hp,hs,hi,hl,high] using [subst_prime,subst_unitArgs]
  have small := bound.allOpen.wk.impE ha
  exact unit_dot_term_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs hi hl ha
    (lt_of_le_of_lt small high) (rows.allOpen.wk.impE ha).andE₂

#print axioms unit_dot_term_zero
#print axioms unit_dot_above

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
