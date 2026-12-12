import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRelativeGaussCoordinate

/-! Read a single stored quadratic coefficient table into the two
scalar operands used by the relative phase packet. The rows go from
highest to lowest cyclotomic power, with the basis coefficient first
and the rational constant second within each row. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSourceRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open CharacterRootObservation (rootSample)
open GaussianCoefficientNameBounds (unit)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumRelativePhaseLabels (selected)
open TerminalVacuumQuadraticGaussBasis (radius)
open TerminalVacuumQuadraticCoordinate (sample matrixValue cap)
open TerminalVacuumRelativeGaussCoordinate (basis)
open TerminalVacuumCyclotomicPowers (generator)
open TwistThetaOrdinaryGaussRows (gaussSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarRow (c : PTm n) := sequence (var 1) one c
def scalarBody : PTm 2 := scalarRow (entry (entry (fstT (var 1)) (var 0)) (sndT (var 1)))
def component (T m s : PTm n) := sequence scalarBody m (pairT T s)

ipra_subst scalarRow
ipra_subst component

private theorem component_row (T m s i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (component T m s) i ≐ scalarRow (entry (entry T i) s) := by
  refine (sequence_decode scalarBody hi).eqTrans ?_
  simp only [scalarBody,inst2,subst_scalarRow,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (scalarRow (entry (entry (var 0) (var 2)) (var 1)) : PTm 3)
    with [fst_pair T s,snd_pair T s,.eqRefl i] using [subst_scalarRow,subst_entry]

/-- The output operand reads exactly its requested coordinate at the
original row index, and each output row is a scalar. -/
theorem component_entry (T m s i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (entry (component T m s) i) zero ≐ entry (entry T i) s := by
  refine (entry_congr (component_row T m s i hi) (.eqRefl zero)).eqTrans ?_
  simpa only [scalarRow,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,one] using
    (sequence_decode (Γ := Γ) (var 1) (x := entry (entry T i) s) (Common.one_le_succ zero))

theorem component_shape (T m s : PTm n) :
    Γ ⊢[PRAAx] rowShape (component T m s) m zero := by
  unfold rowShape
  ipra_enter [hi] using [subst_component,subst_length,subst_entry]
  ipra_scope i sh Δ
  exact (congrFst (component_row (sh T) (sh m) (sh s) i hi)).eqTrans (sequence_length _ _ _)

def constantRows (T P : PTm n) := component T (phi P) one
def basisRows (T P : PTm n) := component T (phi P) zero

/-- Apply the original coordinate packet directly to the stored
two-component table, with both scalar shape checks discharged. -/
theorem source_packet (b d T k a p t : PTm n)
    (hk : Γ ⊢[PRAAx] le k (succ b)) (hd : Γ ⊢[PRAAx] lt one d)
    (cop : Γ ⊢[PRAAx] gcd (succ b) d ≐ one) (ha : Γ ⊢[PRAAx] lt a (succ b))
    (unitAct : Γ ⊢[PRAAx] gcd a (succ b) ≐ one) :
    let P := succ b
    let z := selected P d a
    let w := basis P d p z
    let G := constantRows T P
    let H := basisRows T P
    Γ ⊢[PRAAx] lt z (P*d) ⋏ gcd z (P*d) ≐ one ⋏
      rootSample p (P*d) (rem (d*z) (P*d)) ≐ generator p P a ⋏ w ≐ gaussSum d p ⋏
      distanceBounded (sample G H P k w a t) (matrixValue G H P k (gaussSum d p))
        (phi P*cap G H P (radius d)) (P*unit t) :=
  TerminalVacuumRelativeGaussCoordinate.phase_packet b d (constantRows T (succ b)) (basisRows T (succ b)) k a p t
    (component_shape _ _ _) (component_shape _ _ _) hk hd cop ha unitAct

#print axioms component_entry
#print axioms source_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSourceRows
