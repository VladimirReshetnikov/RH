import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMultiplierTransfer
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeNormTransfer

/-! # Charging the norm of a fixed height multiplier

Let q be the rational norm of a multiplier of degree g. For a clearing
c = g d, add d times its valuation to each signed residual fee. This
charges the exact mean valuation with no rounding at individual primes.
The mesh may be funded from q alone, independently of the residual row.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalDeterminantProduct (localBounds)
open GRH.TerminalGainCopies (copies copies_at repeated)
open GRH.TerminalGainPrice (at_shift at_variable)
open GRH.TerminalGainWeight (column)
open PolynomialBisection (zle_congr zle_refl)
open Products (fact)
open RationalLogarithmRate (under)
open RationalPrimeValuation (nonnegativeTail value)
open RationalSupMetric (numeratorOf denominatorOf)

variable {Γ : List (Fm PTm 1)}

def normRow (B : ZB) (q d : PTm 1) := combine B (multiplierRow q) d

theorem normRow_at {n : ℕ} {Δ : List (Fm PTm n)} (B : ZB) (q d : PTm 1) (p x : PTm n) :
    Δ ⊢[PRAAx] ZT.eq ((normRow B q d).val p x)
      (B.val p x + ZT.ofNat (scalarAt d x)*value p (scalarAt q x)) := by
  apply ZT.derive
  unfold normRow
  rw [ZT.toZ_eq (combine_at B (multiplierRow q) d p x),ZT.toZ_add,ZT.toZ_add,
    ← copies_at,multiplier_at]

theorem normRow_read {Δ : List (Fm PTm 2)} (B : ZB) (q d : PTm 1) :
    Δ ⊢[PRAAx] ZT.eq ((normRow B q d).val (var 0) (var 1))
      (B.val (var 0) (var 1) + ZT.ofNat (Syn.shift d)*value (var 0) (Syn.shift q)) := by
  simpa only [at_shift] using normRow_at (Δ := Δ) B q d (var 0) (var 1)

theorem normRow_bounds (B : ZB) (q d N : PTm 1) :
    Γ ⊢[PRAAx] localBounds (normRow B q d) B q d N (var 0) := by
  unfold localBounds
  ipra_enter [_hi,_hp]
  exact zle_congr rfl (ZT.toZ_eq (normRow_read B q d)) (zle_refl _)

theorem normRow_scaled (B : ZB) (q d g N : PTm 1) {c : PTm 1}
    (factor : Γ ⊢[PRAAx] c ≐ g*d) :
    Γ ⊢[PRAAx] localBounds (copies (normRow B q d) g) (copies B g) q c N (var 0) := by
  unfold localBounds
  ipra_enter [_hi,_hp] with [factor]
  ipra_scope i sh Δ
  have read := ZT.toZ_eq (normRow_read (Δ := Δ) B q d)
  unfold Δ at read
  refine zle_congr rfl ?_ (zle_refl _)
  simp only [copies_at,at_shift,read,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat]
  simp only [Syn.shift]
  rw [natEq factor,Q.mk_mul,map_mul]
  ring

variable {s : Scale} {B : ZB} {q d g k M L E : PTm 1} {a b ζ H : ZT 1}

/-- The residual row costs H with real allowance b. The norm consumes
at most g times the difference between b and the requested real term a.
A binary bound on q or a mass estimate pays for the single mesh error. -/
theorem normRow_price (hw : s.w = column M L) (hf : s.F = fact L)
    (hd : Γ ⊢[PRAAx] le one s.K) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (hg : Γ ⊢[PRAAx] le one g) (factor : Γ ⊢[PRAAx] s.c ≐ g*d)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) s.K ζ)
    (tail : Γ ⊢[PRAAx] nonnegativeTail q s.N)
    (room : Γ ⊢[PRAAx] le (s.U*s.F*k) (g*E))
    (mesh : Γ ⊢[PRAAx] transferMesh s (copies (normRow B q d) g) (copies B g) q M k (g*E))
    (budget : Γ ⊢[PRAAx] zle (ZT.ofNat g*a+ζ) (ZT.ofNat g*b))
    (price : Γ ⊢[PRAAx] bound s b B H) :
    Γ ⊢[PRAAx] bound s a (normRow B q d) (H+ZT.ofNat E) := by
  have residual : Γ ⊢[PRAAx] bound s (ZT.ofNat g*a+ζ) (copies B g) (ZT.ofNat g*H) := by
    have eq := repeated (Γ := Γ) B s.w g s.N (var 0)
    rw [at_variable] at eq
    unfold bound total at price ⊢
    ipra_zle 𝔞 g*zsl price + 𝔞 (s.U*s.F*s.c)*zsl budget with -𝔞 (s.K*s.U)*ZT.toZ_eq eq
  have localTest := normRow_scaled B q d g s.N factor
  have h := transfer_on_mesh hw hf hd hm hl arch tail localTest room mesh residual
  apply bound_of_copies hg
  exact mono h (le_refl _) (le_refl _) (by ipra_zle 0)

#print axioms normRow_at
#print axioms normRow_read
#print axioms normRow_bounds
#print axioms normRow_scaled
#print axioms normRow_price

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
