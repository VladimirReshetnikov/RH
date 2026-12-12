import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSplitPrice

/-! Price both determinant changes, with signed allowances at the
outer power. The only rank factor is on the original rounded gain. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalPrimeValuation (value nonzero ratio value_ratio value_power value_multiply)
open RationalScalarPowerGaussianEmbedding (power)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexEffective (request)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalar (p : PTm n) (u : ZT n) := ratio p u.pos u.neg

def charge (p k P : PTm n) (a l r : ZT n) :=
  multiply (scalar p l) (multiply (scalar p r) (power (power (scalar p (-a)) (k+k)) P))

theorem amount (p k P : PTm n) (a l r : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    let c := charge p k P a l r
    Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) (l+r+ZT.ofNat P*(ZT.ofNat (k+k)*(-a))) := by
  intro c
  have h := value_ratio p (-a).pos (-a).neg hp
  have t := value_power p _ (k+k) hp h.andE₁
  have i := value_power p _ P hp t.andE₁
  have j := value_ratio p r.pos r.neg hp
  have b := value_multiply p _ _ hp j.andE₁ i.andE₁
  have e := value_ratio p l.pos l.neg hp
  have f := value_multiply p _ _ hp e.andE₁ b.andE₁
  refine .andI f.andE₁ (ZT.derive ?_)
  unfold c charge scalar
  rw [ZT.toZ_eq f.andE₂,ZT.toZ_add,ZT.toZ_eq e.andE₂,ZT.toZ_eq b.andE₂,ZT.toZ_add,
    ZT.toZ_eq j.andE₂,ZT.toZ_eq i.andE₂,ZT.toZ_mul,ZT.toZ_eq t.andE₂,ZT.toZ_mul,
    ZT.toZ_eq h.andE₂,ZT.toZ_add,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_mul]
  exact (_root_.add_assoc _ _ _).symm

variable (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

def fees (p x m : PTm n) (l b : ZT n) :=
  let z := Syn.shift x
  let w := Syn.shift p
  let y := pairT w z
  let index := ZT.ofNat (two*request s P τ h w z)
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    zle (ZT.subst (fun i => var i.succ) (l+b)) (index+ZT.ofNat (scalarAt u z)*G.val (var 0) y+V.val (var 0) y))

private theorem cancel (k z : PTm n) (a l b v d : ZT n)
    (e : Γ ⊢[PRAAx] ZT.eq v (l+b+ZT.ofNat z*(ZT.ofNat (k+k)*(-a))))
    (f : Γ ⊢[PRAAx] zle (l+b) d) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (z*two*k)*a-d+v) (ZT.ofNat zero) := by
  ipra_zle zsl f with -ZT.toZ_eq e

theorem funded (p x m : PTm n) (l b : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hfees : Γ ⊢[PRAAx] fees s P τ h u G V p x m l b) :
    let c := charge p (scalarAt r x) (scalarAt P x) (s.rounded.val p x) l b
    Γ ⊢[PRAAx] nonzero c ⋏ room s P τ h r u G V p x c m := by
  intro c
  have paid := amount p (scalarAt r x) (scalarAt P x) (s.rounded.val p x) l b hp
  have e := paid.andE₂
  refine .andI paid.andE₁ ?_
  unfold room
  ipra_enter [hi] with [e] using [SignedGammaWindowSelection.Grid.subst_scalarAt]
  ipra_scope i sh Δ shifting [x]
  have data := hfees.allOpen.wk.impE hi
  simp only [Syn.shift,ZT.subst_add] at data
  unfold TerminalEffectivePrice.due
  exact cancel _ (scalarAt P x') _ _ _ _ _ e data

#print axioms amount
#print axioms funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
