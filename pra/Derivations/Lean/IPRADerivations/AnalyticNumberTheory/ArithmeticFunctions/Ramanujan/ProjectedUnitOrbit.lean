import IPRADerivations.Algebra.FiniteAlgebra.CyclicUnitOrbit
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RamanujanDilation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalFractions

/-! # The unit orbit of a projected cyclic vector

The orbit sum is invariant under every unit and remains in the image
of the projector. Its constant coordinate determines the scalar by
which it multiplies the projector, hence also all projected pairings. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open CyclicRing (ofVector of_eq of_one of_times of_dilate dilation product_eq
  reduce subst_reduce reduce_at times subst_times)
open CyclicUnitOrbit (orbit subst_orbit body payload subst_payload trace
  body_unit body_off orbit_unit_at orbit_zero product_sum orbit_at)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply multiply_guard)
open RationalDivision (rationalEq_of_eq divide_congr multiply_recode_right)
open RationalFiniteSum (sum)
open RationalIntegerNormalization (normalize_integer)
open RationalNaturalFractions (scale_fraction)
open RationalNormalForm (normalize_fixed_point)
open RationalSignedInteger (natCode normalize_one)
open Totient (phi)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i u A Y : PTm n}

theorem orbit_invariant (Y : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] rationalUnitInvariant N (orbit N Y) := by
  unfold rationalUnitInvariant
  ipra_enter [hi,_hw,hw] with [hn] using
    [subst_orbit,subst_entry,subst_rationalEq,↓Gcd.subst_gcd,rem]
  exact rationalEq_of_eq (orbit_unit_at (Syn.shift (Syn.shift Y)) hn hi hw)

private theorem fixed_dilate (hn : Γ ⊢[PRAAx] le two N) (hu : Γ ⊢[PRAAx] gcd u N ≐ one)
    (hf : Γ ⊢[PRAAx] reduce N (times N (rationalProjector N) Y) ≐ reduce N Y) :
    Γ ⊢[PRAAx] times N (rationalProjector N) (dilate N u Y) ≐ reduce N (dilate N u Y) := by
  have fixed := (of_times Γ N (rationalProjector N) Y).symm.trans ((of_eq Γ N).mpr hf)
  have h := congrArg (dilation hn hu) fixed
  rw [map_mul,dilation_rationalProjector] at h
  refine product_eq Γ N (Z := rationalBasis N zero) (W := dilate N u Y) ?_
  rw [of_one,_root_.one_mul,of_dilate _ hn hu]
  exact h

private theorem orbit_fixed_at (hi : Γ ⊢[PRAAx] lt i N) (hn : Γ ⊢[PRAAx] le two N)
    (hf : Γ ⊢[PRAAx] reduce N (times N (rationalProjector N) Y) ≐ reduce N Y) :
    Γ ⊢[PRAAx] entry (times N (rationalProjector N) (orbit N Y)) i ≐ entry (orbit N Y) i := by
  refine ipra_chain [product_sum (rationalProjector N) Y hi,
    rational_sum_congr_bounded body body N _ _ ?_, ← orbit_at Y hi]
  ipra_bind u _hu with [hi,hn,hf] shifting [N,Y,i] using
    [subst_payload,subst_reduce,subst_times,subst_rationalProjector,subst_rationalBasis]
  ipra_cases eq_or_ne (gcd u N') one as [unit,off] with [hi,hn,hf]
  · exact ipra_chain [body_unit (rationalProjector N') Y' hi unit,
      entry_congr (fixed_dilate hn unit hf) (.eqRefl i'),
      ← body_unit (rationalBasis N' zero) Y' hi unit]
  · exact (body_off (rationalProjector N') Y' hi off).eqTrans
      (body_off (rationalBasis N' zero) Y' hi off).eqSymm

theorem orbit_fixed (hn : Γ ⊢[PRAAx] le two N)
    (fixed : ofVector Γ N (rationalProjector N) * ofVector Γ N Y = ofVector Γ N Y) :
    Γ ⊢[PRAAx] times N (rationalProjector N) (orbit N Y) ≐ orbit N Y := by
  have hf : Γ ⊢[PRAAx] reduce N (times N (rationalProjector N) Y) ≐ reduce N Y :=
    (of_eq Γ N).mp ((of_times Γ N _ _).trans fixed)
  refine packed_vectors_eq_of_entries N _ _ ⟨vectorBody,_,rfl⟩ ⟨vectorBody,_,rfl⟩ ?_
  ipra_enter [hi] with [hn,hf] using
    [subst_times,subst_reduce,subst_rationalProjector,subst_orbit]
  exact orbit_fixed_at hi hn hf

theorem projector_trace (hp : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] trace N (rationalProjector N) ≐ natCode (phi N) := by
  exact ipra_chain [multiply_congr (.eqRefl (natCode N)) (rationalProjector_zero hp),
    ← scale_fraction N (phi N) N hp,
    normalize_integer (ZT.ofNat (N*phi N)) (ZT.ofNat (phi N)) N hp (by ipra_lc),
    ← normalize_one (ZT.ofNat (phi N))]

private theorem orbit_scaled_zero (Y : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] entry (orbit N Y) zero ≐
      entry (rationalScale N (trace N Y) (rationalProjector N)) zero := by
  have hp := le_trans Common.one_le_two hn
  exact ipra_chain [orbit_zero Y hn, multiply_congr (projector_trace hp).eqSymm (.eqRefl _),
    multiply_associative (natCode N) (entry (rationalProjector N) zero) (entry Y zero),
    multiply_congr (.eqRefl _) (multiply_commutative _ _),
    ← multiply_associative (natCode N) (entry Y zero) (entry (rationalProjector N) zero),
    ← rational_scale_at N (trace N Y) (rationalProjector N) zero hp]

theorem orbit_readout (hn : Γ ⊢[PRAAx] le two N)
    (fixed : ofVector Γ N (rationalProjector N) * ofVector Γ N Y = ofVector Γ N Y) :
    Γ ⊢[PRAAx] projectorReadout N (orbit N Y) ≐ trace N Y := by
  have hp := le_trans Common.one_le_two hn
  have h := (cyclic_product_comm N (orbit N Y) (rationalProjector N)).eqTrans
    (orbit_fixed hn fixed)
  have h0 := (entry_congr h (.eqRefl zero)).eqTrans (orbit_scaled_zero Y hn)
  exact ipra_chain [divide_congr h0 (.eqRefl _),
    projectorReadout_of_scale (α := trace N Y) hp,
    normalize_fixed_point (trace N Y) (multiply_guard (natCode N) (entry Y zero))]

/-- Summing the unit dilations of a projected vector gives its trace times the projector. -/
theorem unit_orbit (hn : Γ ⊢[PRAAx] le two N)
    (fixed : ofVector Γ N (rationalProjector N) * ofVector Γ N Y = ofVector Γ N Y) :
    Γ ⊢[PRAAx] orbit N Y ≐ rationalScale N (trace N Y) (rationalProjector N) := by
  refine ipra_chain [← orbit_fixed hn fixed,
    projector_unit_invariant_readout_left (le_trans Common.one_le_two hn) (orbit_invariant Y hn), ?_]
  ipra_congr_app rationalScale [.eqRefl N,orbit_readout hn fixed,.eqRefl (rationalProjector N)]
    using [subst_rationalScale]

theorem sum_projected (A : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hn : Γ ⊢[PRAAx] le two N)
    (fixedY : ofVector Γ N (rationalProjector N) * ofVector Γ N Y = ofVector Γ N Y) :
    Γ ⊢[PRAAx] sum body N (payload N A Y i) ≐
      multiply (trace N Y) (entry (times N A (rationalProjector N)) i) := by
  have h : Γ ⊢[PRAAx] times N A (orbit N Y) ≐
      times N A (rationalScale N (trace N Y) (rationalProjector N)) := by
    ipra_congr_app times [.eqRefl N,.eqRefl A,unit_orbit hn fixedY] using [subst_times]
  exact ipra_chain [← product_sum A Y hi, entry_congr h (.eqRefl i),
    rational_product_scale_right_at (cyclicTensor N) N (trace N Y) A (rationalProjector N) i hi]

theorem sum_pairing (hi : Γ ⊢[PRAAx] lt i N) (hn : Γ ⊢[PRAAx] le two N)
    (fixedA : ofVector Γ N (rationalProjector N) * ofVector Γ N A = ofVector Γ N A)
    (fixedY : ofVector Γ N (rationalProjector N) * ofVector Γ N Y = ofVector Γ N Y) :
    Γ ⊢[PRAAx] sum body N (payload N A Y i) ≐ multiply (trace N Y) (entry A i) := by
  have e : Γ ⊢[PRAAx] times N A (rationalProjector N) ≐ reduce N A := by
    refine product_eq Γ N (Z := rationalBasis N zero) (W := A) ?_
    rw [of_one,_root_.one_mul,_root_.mul_comm,fixedA]
  exact ipra_chain [sum_projected A hi hn fixedY,
    multiply_congr (.eqRefl _) ((entry_congr e (.eqRefl i)).eqTrans (reduce_at A hi)),
    multiply_recode_right _ _]

#print axioms orbit_invariant
#print axioms orbit_fixed
#print axioms projector_trace
#print axioms orbit_readout
#print axioms unit_orbit
#print axioms sum_projected
#print axioms sum_pairing

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
