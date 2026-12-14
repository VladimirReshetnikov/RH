import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductFiltered

/-! Recover the occurrence code, address bounds and exact lifted value directly from a bounded term of the network polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open ReplayLinear (gradesAt transposeInput tariffsAt)
open GradeBudget (partner)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readAtom (b W e u l : PTm n) :=
  factorAtom e (indexSite b W u) (indexRow b W u) l (indexLabel W u)
ipra_subst readAtom [subst_factorAtom,subst_indexSite,subst_indexRow,subst_indexLabel]

variable (a : FamilyNetwork n)

def edgePolynomial (H b d e : PTm n) :=
  coupledSeries a.p a.degree a.S H (transposeInput a H (tariffsAt a b) b)
    d (slotCount a.Q b) a.Q b a.m (entry a.forward e) (pw a.p (entry a.edges e))

theorem read_atom (H b d e u l : PTm n)
    (he : Γ ⊢[PRAAx] lt e a.r) (hu : Γ ⊢[PRAAx] lt u (count (edgePolynomial a H b d e)))
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    let P := edgePolynomial a H b d e
    let t := readAtom b (pw (succ d) (slotCount a.Q b)) e u l
    Γ ⊢[PRAAx] factorValid a.Q a.r b a.degree t ⋏
      atomJ t ≐ exponent P u ⋏ inst2 atomValue t (networkDataAt a H b d) ≐ entry (vector P u) l := by
  intro P t
  let W := pw (succ d) (slotCount a.Q b)
  have x := coupled_read a.p a.degree a.S H (transposeInput a H (tariffsAt a b) b)
    d (slotCount a.Q b) a.Q b a.m (entry a.forward e) (pw a.p (entry a.edges e)) u l hu hl
  have v := factor_atom_at (Γ := Γ) e (indexSite b W u) (indexRow b W u) l (indexLabel W u)
  have leq := v.andE₂.andE₂.andE₂.andE₁
  have jeq := v.andE₂.andE₂.andE₂.andE₂
  refine .andI (.andI (lt_congr v.andE₁.eqSymm (.eqRefl _) he)
    (.andI (lt_congr v.andE₂.andE₁.eqSymm (.eqRefl _) x.andE₁)
    (.andI (lt_congr v.andE₂.andE₂.andE₁.eqSymm (.eqRefl _) x.andE₂.andE₁)
      (lt_congr leq.eqSymm (.eqRefl _) hl)))) ?_
  have y := x.andE₂.andE₂.andE₂
  refine .andI (jeq.eqTrans y.andE₁.eqSymm) ?_
  refine (atom_value_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ y.andE₂.eqSymm)
  ipra_rw [v.andE₁,v.andE₂.andE₁,v.andE₂.andE₂.andE₁,leq,jeq] using
    [subst_pairedCoefficient,subst_entry]

#print axioms read_atom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
