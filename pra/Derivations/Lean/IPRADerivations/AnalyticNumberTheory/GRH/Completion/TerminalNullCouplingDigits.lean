import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingEnumerate

/-! Recover the factor at any occurrence using the corresponding digits of the two indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1610000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)
open ReplayLinear (transposeInput tariffsAt)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (integral_multiply)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem enumerated_at (p Q b F W A J L t w i v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    let s := repeatedCount p J i + v
    Γ ⊢[PRAAx] occurrence (enumerated p Q b F W A J L t w) i v ≐
      readAtom b W (entry A i) (digit (Q*b*W) t s) (digit F w s) := by
  intro s
  refine (choices_at p b W A J (addressDigits p J L (Q*b*W) t) (addressDigits p J L F w)
    L i v hi hv).eqTrans ?_
  ipra_rw [address_digits_at p J L (Q*b*W) t i v hi hv,address_digits_at p J L F w i v hi hv]
    using [subst_readAtom]

theorem enumerated_atom (a : FamilyNetwork n) (H b d A J L t w i v : PTm n)
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (ht : Γ ⊢[PRAAx] lt t (pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L)))
    (hw : Γ ⊢[PRAAx] lt w (pw a.degree (repeatedCount a.p J L)))
    (hi : Γ ⊢[PRAAx] lt i L) (hv : Γ ⊢[PRAAx] lt v (pw a.p (entry J i))) :
    let W := pw (succ d) (slotCount a.Q b)
    let s := repeatedCount a.p J i + v
    let P := edgePolynomial a H b d (entry A i)
    let u := digit (a.Q*b*W) t s
    let z := occurrence (enumerated a.p a.Q b a.degree W A J L t w) i v
    Γ ⊢[PRAAx] atomJ z ≐ exponent P u ⋏
      inst2 atomValue z (networkDataAt a H b d) ≐ entry (vector P u) (digit a.degree w s) := by
  intro W s P u z
  have pos := occurrence_position_lt _ _ _ _ _ hi hv
  have size : Γ ⊢[PRAAx] count P ≐ a.Q*b*W := coupled_count _ _ _ _ _ _ _ _ _ _ _ _
  have hu := lt_congr (.eqRefl _) size.eqSymm (pick_digit_bound _ _ _ _ ht pos)
  have read := read_atom a H b d (entry A i) u (digit a.degree w s) (selected_edge_lt _ _ _ _ ha hi)
    hu (pick_digit_bound _ _ _ _ hw pos)
  have e := enumerated_at a.p a.Q b a.degree W A J L t w i v hi hv
  unfold z
  ipra_rw [e] using [subst_atomJ,subst_inst2]
  exact read.andE₂

#print axioms enumerated_at
#print axioms enumerated_atom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
