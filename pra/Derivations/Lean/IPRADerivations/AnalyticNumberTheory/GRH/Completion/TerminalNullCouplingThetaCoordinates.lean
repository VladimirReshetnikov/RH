import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource

/-! Coordinate comparison for the raw exponential sum in the monic algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector)

variable {Γ : List (Fm PTm 1)}

/-- A packed target has no unused tail beyond its F entries. -/
theorem raw_equal_congr (s : SourcePlan) (a : FamilyNetwork 1) (b d j F y : PTm 1) (Z : PTm 2)
    (hy : ∃ (f : PTm 2) (x : PTm 1), y = sequence f F x)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift (s.rawVector a b d j F Z)) (var 0) ≐ entry (Syn.shift y) (var 0))) :
    Γ ⊢[PRAAx] s.rawVector a b d j F Z ≐ y :=
  packed_vectors_eq_of_entries F _ y ⟨_,_,rfl⟩ hy e

theorem of_coordinates (s : SourcePlan) (a : FamilyNetwork 1) (b d j F R S y : PTm 1) (Z : PTm 2)
    (hi : Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (d+d))) y))
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift (s.rawVector a b d j F Z)) (var 0) ≐
      entry (Syn.shift (scalarVector (pw a.p (d+d)) F
        (scalarResidue a.p (d+d) (multiply (natCode (pw a.p (d+d))) y))
        (unit (monicPacket (pw a.p (d+d)) F R S)))) (var 0))) :
    Γ ⊢[PRAAx] localEquality a.p d F R S y (s.rawVector a b d j F Z) :=
  .andI hi (raw_equal_congr s a b d j F _ Z ⟨_,_,rfl⟩ e)

#print axioms raw_equal_congr
#print axioms of_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
