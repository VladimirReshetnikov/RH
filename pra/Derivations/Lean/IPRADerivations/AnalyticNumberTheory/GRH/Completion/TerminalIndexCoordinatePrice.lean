import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexCoordinates

/-! The two change costs are added once, independently of the
number of selected columns. Only the paired gain is multiplied by
that number. All three quantities are priced before the outer power. -/

set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalPrimeValuation (value nonzero ratio value_ratio value_power value_multiply)
open RationalScalarPowerGaussianEmbedding (power)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalIndexEffective (request)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedPaid (margin)
open TerminalWeightedScalar (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairedCost (p k c : PTm n) (a : ZT n) :=
  multiply (multiply (power (scalar p (-a)) (k+k)) (ratio p c zero)) (ratio p c zero)

theorem paired_price (p k c m T U V : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (t : Γ ⊢[PRAAx] matrix p (power (scalar p (-a)) (k+k)) T m)
    (u : Γ ⊢[PRAAx] matrix p (ratio p c zero) U m)
    (v : Γ ⊢[PRAAx] matrix p (ratio p c zero) V m) :
    Γ ⊢[PRAAx] matrix p (pairedCost p k c a) (restored T U V m) m :=
  TerminalWeightedPower.compose _ _ _ _ _ _ hp (TerminalWeightedPower.compose _ _ _ _ _ _ hp t v) u

theorem paired_value (p k c : PTm n) (a : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    let w := pairedCost p k c a
    Γ ⊢[PRAAx] nonzero w ⋏ ZT.eq (value p w)
      (ZT.ofNat (k+k)*(-a)+ZT.ofNat c+ZT.ofNat c) := by
  intro w
  have h := value_ratio p (-a).pos (-a).neg hp
  have t := value_power p _ (k+k) hp h.andE₁
  have i := value_ratio p c zero hp
  have b := value_multiply p _ _ hp t.andE₁ i.andE₁
  have f := value_multiply p _ _ hp b.andE₁ i.andE₁
  refine .andI f.andE₁ (ZT.derive ?_)
  unfold w pairedCost scalar
  rw [ZT.toZ_eq f.andE₂,ZT.toZ_add,ZT.toZ_eq b.andE₂,ZT.toZ_add,ZT.toZ_eq i.andE₂,
    ZT.toZ_eq t.andE₂,ZT.toZ_mul,ZT.toZ_eq h.andE₂,ZT.toZ_add,ZT.toZ_add,ZT.toZ_mul]
  rfl

private theorem cost_at_power (k z c C : PTm n) (a v d : ZT n)
    (e : Γ ⊢[PRAAx] ZT.eq v (ZT.ofNat (k+k)*(-a)+ZT.ofNat c+ZT.ofNat c))
    (scale : Γ ⊢[PRAAx] z*c ≐ C)
    (f : Γ ⊢[PRAAx] zle (ZT.ofNat C+ZT.ofNat C) d) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (z*two*k)*a-d+ZT.ofNat z*v) (ZT.ofNat zero) := by
  ipra_zle zsl f with -𝔞 z*ZT.toZ_eq e - 𝔞 two*natEq scale

variable (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

theorem paired_funded (p x m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] fees s P τ h u G V p x m
      (ZT.ofNat (request s P τ h p x)) (ZT.ofNat (request s P τ h p x))) :
    let c := pairedCost p (scalarAt r x) (request s one τ h p x) (s.rounded.val p x)
    Γ ⊢[PRAAx] nonzero c ⋏ margin s P τ h r u G V p x c m := by
  intro c
  have scale : Γ ⊢[PRAAx] scalarAt P x*request s one τ h p x ≐ request s P τ h p x := by
    have oneAt : scalarAt one x = one := by simp only [scalarAt,one,PTm.subst_succ,PTm.subst_zero]
    dsimp only [request]
    rw [oneAt]
    ipra_ring
  have v := paired_value p (scalarAt r x) (request s one τ h p x) (s.rounded.val p x) hp
  have e := v.andE₂
  refine .andI v.andE₁ ?_
  unfold margin
  ipra_enter [hi] with [e,scale] using [subst_scalarAt,TerminalEffectivePrice.subst_request]
  ipra_scope i sh Δ shifting [x]
  have d := f.allOpen.wk.impE hi
  simp only [Syn.shift,ZT.subst_add,ZT.subst_ofNat,TerminalEffectivePrice.subst_request] at d
  unfold TerminalEffectivePrice.due
  exact cost_at_power _ (scalarAt P x') _ _ _ _ _ e scale d

#print axioms paired_price
#print axioms paired_value
#print axioms paired_funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
