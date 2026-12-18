import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTable
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmRate

/-! # A height inequality from a signed row at each prime

Write the row as an upper cap on the negative valuation of a rational
number. The table stores its negation as a gain. Padding up to the
denominator of a power is internal to the proof, so the harmonic mesh
covers only the original rows.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GammaEulerMesh (factorial_positive)
open Primes (prime)
open PolynomialBisection (zle_congr)
open Products (fact)
open RationalLogarithmRate (under under_congr change_scale)
open RationalPrimeProductHeight (signedBounds signedCap finitePrice signed_log_height)
open RationalPrimeValuation (value subst_value)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalGainFold (weighted)
open TerminalGainTable (table subst_table initial padding horizon)
open TerminalPlaceLog (weight total)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N C M L x q S m D : PTm n} {a : ZT n}

theorem finite_price (R : ZB) (w : PTm 2) (m : PTm n)
    (h : Γ ⊢[PRAAx] le N C) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*N) L) (logs : Γ ⊢[PRAAx] reads w M L N x) :
    Γ ⊢[PRAAx] finitePrice (table (-R) N C x) C m (M*fact L)
      (ZT.ofNat m*(ZT.ofNat M*(weighted R w).sum N x+ZT.ofNat (fact L*size R N x))) := by
  have hd := Common.one_le_mul _ _ hm (factorial_positive (Γ := Γ) L)
  have mass : Γ ⊢[PRAAx] total (table (-R) N C x) C ≐ size R N x :=
    (mass_eq (-R) _ _ _ h).eqTrans (add_comm _ _)
  have val : ZT.toZ Γ (weight (table (-R) N C x) C M L) = ZT.toZ Γ ((weighted R w).sum N x) := by
    rw [ZT.toZ_eq (weight_eq (-R) w N C x M L h logs),ZT.toZ_neg,
      show ZT.toZ Γ ((weighted (-R) w).sum N x) = _ from ZB.toZ_sum_neg (weighted R w) N x,neg_neg]
  refine under_congr hd (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
    (TerminalPlaceLog.finite_price m hm (horizon (-R) N C x M L hl))
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat,Q.mk_mul,map_mul,val,natEq mass]

def upperBounds (R : ZB) (N x q S m : PTm n) := Fm.all (prime (var 0) ⟶
  (lt (var 0) (Syn.shift N) ⟶ zle (-(ZT.ofNat (Syn.shift S)*value (var 0) (Syn.shift q)))
    (ZT.ofNat (Syn.shift m)*R.val (var 0) (Syn.shift x))) ⋏
  (le (Syn.shift N) (var 0) ⟶ zle (ZT.ofNat zero) (value (var 0) (Syn.shift q))))

ipra_subst upperBounds [Syn.subst_shift,Syn.shift_subst,ZB.subst_val,subst_value,ZT.subst_mul,
  ZT.subst_ofNat,ZT.subst_neg]

theorem signed_bounds {R : ZB} (hc : Γ ⊢[PRAAx] le N C)
    (places : Γ ⊢[PRAAx] upperBounds R N x q S m) :
    Γ ⊢[PRAAx] signedBounds (table (-R) N C x) C q S m := by
  unfold signedBounds
  ipra_enter [hi,hp] with [hc] using [subst_table]
  ipra_scope p sh Δ shifting [N,C,x,q,S,m]
  have h := places.allOpen.wk.wk.impE hp
  ipra_cases (lt_or_le p N') as [early,late] with [hi,hc,h]
  · have eq := initial (-R) N' C' p x' early hc
    have e : _ ⊢[PRAAx] ZT.eq (signedCap (table (-R) N' C' x') p) (R.val p x') :=
      ZT.eq_of_parts eq.andE₁ eq.andE₂
    refine zle_congr rfl ?_ (h.andE₁.impE early)
    rw [ZT.toZ_mul,ZT.toZ_mul]
    exact congrArg (_ * ·) (ZT.toZ_eq e).symm
  · have eq := padding (-R) N' C' p x' hi late
    have e : _ ⊢[PRAAx] ZT.eq (signedCap (table (-R) N' C' x') p) (ZT.ofNat zero) :=
      ZT.eq_of_parts eq.andE₁ eq.andE₂
    have bound : (le N' p :: Δ) ⊢[PRAAx] zle (-(ZT.ofNat S'*value p q')) (ZT.ofNat m'*ZT.ofNat zero) := by
      ipra_zle 𝔞 S'*zsl (h.andE₂.impE late)
    refine zle_congr rfl ?_ bound
    rw [ZT.toZ_mul,ZT.toZ_mul]
    exact congrArg (_ * ·) (ZT.toZ_eq e).symm

theorem signed_height (R : ZB) (w : PTm 2)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*N) L)
    (logs : Γ ⊢[PRAAx] reads w M L N x)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D a)
    (places : Γ ⊢[PRAAx] upperBounds R N x q S m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat (S*M*fact L)*a +
      ZT.ofNat (D*m)*(ZT.ofNat M*(weighted R w).sum N x+ZT.ofNat (fact L*size R N x))) := by
  let C := N + succ (denominatorOf (power q S))
  have hc : Γ ⊢[PRAAx] le N C := le_add_right _ _
  have cover : Γ ⊢[PRAAx] lt (denominatorOf (power q S)) C := le_add_left _ _
  have hf := Common.one_le_mul _ _ hm (factorial_positive (Γ := Γ) L)
  have rate := Common.one_le_mul _ _ hd hf
  have h := signed_log_height rate cover (signed_bounds hc places)
    (change_scale (b := ZT.ofNat (M*fact L)*a) hd rate arch (by
      apply ZT.derive
      simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
      ring))
    (change_scale (b := ZT.ofNat D * (ZT.ofNat m *
      (ZT.ofNat M*(weighted R w).sum N x+ZT.ofNat (fact L*size R N x))))
      hf rate (finite_price R w m hc hm hl logs) (by
        apply ZT.derive
        simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
        ring))
  ipra_zle zsl h

#print axioms finite_price
#print axioms signed_bounds
#print axioms signed_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight
