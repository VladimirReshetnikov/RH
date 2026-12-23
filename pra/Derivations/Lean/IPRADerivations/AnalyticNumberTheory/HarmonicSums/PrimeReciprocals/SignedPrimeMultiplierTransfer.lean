import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMultiplierMesh
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTail

/-! # Transferring signed heights on a fixed harmonic mesh

One may charge the binary size of the rational multiplier instead of
counting the two tables separately. The error then remains small even
when the signed tables contain large common contributions. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalDeterminantProduct (localBounds primeMajorant)
open GRH.TerminalGainCopies (copies)
open GRH.TerminalGainPrice (at_shift)
open GRH.TerminalGainWeight (column size_neg)
open Products (fact)
open RationalLogarithmRate (under)
open RationalPrimeValuation (nonnegativeTail value)
open RationalSupMetric (numeratorOf denominatorOf)

variable {Γ : List (Fm PTm 1)} {s : Scale} {A B : ZB} {q M L d E : PTm 1} {a ζ H : ZT 1}

theorem subtract_multiplier (h : Γ ⊢[PRAAx] localBounds A B q s.c s.N (var 0)) :
    Γ ⊢[PRAAx] primeMajorant (combine A (-copies (multiplierRow q) s.c) one) B s.N := by
  unfold primeMajorant
  ipra_enter [hi,hp]
  ipra_scope i sh Δ
  have hq := (h.allOpen.wk.wk.impE hi).impE hp
  have e : Δ ⊢[PRAAx] ZT.eq
      ((combine A (-copies (multiplierRow q) s.c) one).val i (var 1))
      (A.val i (var 1)-ZT.ofNat (Syn.shift s.c)*value i (Syn.shift q)) := by
    have read := combine_at (Δ := Δ) A (-copies (multiplierRow q) s.c) one i (var 1)
    simp only [scalarAt,one,PTm.subst_succ,PTm.subst_zero] at read
    apply ZT.derive
    rw [ZT.toZ_eq read,ZT.toZ_add,ZT.toZ_mul,ZB.toZ_val_neg,multiplier_at,at_shift,at_shift,
      ZT.toZ_sub,ZT.toZ_ofNat]
    ipra_simps
    ring
  change Δ ⊢[PRAAx] zle (A.val i (var 1))
    (B.val i (var 1)+ZT.ofNat (Syn.shift s.c)*value i (Syn.shift q)) at hq
  refine IntOrder.zle_congr (ZT.toZ_eq e).symm rfl ?_
  ipra_zle zsl hq

/-- A bound on the table size or on the multiplier alone is sufficient. -/
def transferMesh (s : Scale) (A B : ZB) (q M d E : PTm 1) :=
  allowance s (B + -A) one M E ⋎ le (zabs (numeratorOf q)*denominatorOf q) (pw two (M*d))

theorem transfer_on_mesh (hw : s.w = column M L) (hf : s.F = fact L)
    (hd : Γ ⊢[PRAAx] le one s.K) (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) s.K ζ)
    (tail : Γ ⊢[PRAAx] nonnegativeTail q s.N)
    (places : Γ ⊢[PRAAx] localBounds A B q s.c s.N (var 0))
    (room : Γ ⊢[PRAAx] le (s.U*s.F*d) E)
    (pay : Γ ⊢[PRAAx] transferMesh s A B q M d E)
    (price : Γ ⊢[PRAAx] bound s (a+ζ) B H) :
    Γ ⊢[PRAAx] bound s a A (H+ZT.ofNat E) := by
  unfold transferMesh at pay
  ipra_cases pay as [mass,bits] with [hd,hm,hl,arch,tail,places,price,room]
  · exact transfer_tail hw hf hd hm hl arch tail places mass price
  have upper := upper_of_clears (s := s) tail (multiplier_clears s q)
  refine transfer hw hf hd hm hl arch upper ?_ (subtract_multiplier (s := s) places) price
  have small := multiplier_mesh s.c s.N arch.andE₁.andE₁ bits
  unfold allowance
  ipra_rw [size_neg (copies (multiplierRow q) s.c) s.N (var 0)]
  ipra_le 𝔞 (s.U*s.F)*sl small + 𝔞 (s.c*M)*sl room

#print axioms subtract_multiplier
#print axioms transfer_on_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
