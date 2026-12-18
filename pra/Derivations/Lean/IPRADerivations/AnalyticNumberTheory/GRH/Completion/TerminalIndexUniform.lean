import IPRADerivations.Foundations.SignedUniformColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexMatched

/-! # Uniform signed allowances for the two inverse determinants

Use the same two signed charges in every embedding. The unpowered
comparison suffices for any exponent, including exponent zero. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform uniform_at)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalIndexEffective (request)
open TerminalEffectivePrice (subst_request)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h u : PTm 1)

theorem request_scale (p x : PTm n) :
    Γ ⊢[PRAAx] scalarAt P x*request s one τ h p x ≐ request s P τ h p x := by
  have oneAt : scalarAt one x = one := by simp only [scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  dsimp only [request]
  rw [oneAt]
  ipra_ring

theorem subst_scaled {m : ℕ} (σ : Fin n → PTm m) (j : PTm n) (l : ZT n) :
    (scaled j l).subst σ = scaled (Syn.subst σ j) (l.subst σ) := by
  simp only [scaled,ZT.subst,PTm.subst_mul]

theorem scaled_eq (j : PTm n) (l : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (scaled j l) (ZT.ofNat j*l) := by
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [scaled,ZT.toZ,Q.mk_mul,map_mul]
  ring

private theorem scaled_bound (j k c d : PTm n) (l b g v G V : ZT n)
    (e : Γ ⊢[PRAAx] j*c ≐ d)
    (hg : Γ ⊢[PRAAx] ZT.eq G (ZT.ofNat j*g)) (hv : Γ ⊢[PRAAx] ZT.eq V (ZT.ofNat j*v))
    (f : Γ ⊢[PRAAx] zle (l+b) (ZT.ofNat (two*c)+ZT.ofNat k*g+v)) :
    Γ ⊢[PRAAx] zle (scaled j l+scaled j b) (ZT.ofNat (two*d)+ZT.ofNat k*G+V) := by
  have left := scaled_eq (Γ := Γ) j l
  have right := scaled_eq (Γ := Γ) j b
  ipra_zle 𝔞 j*zsl f with -𝔞 two*natEq e + 𝔞 k*ZT.toZ_eq hg + ZT.toZ_eq hv -
    ZT.toZ_eq left - ZT.toZ_eq right

def allowance (g v : ZB) (p x : PTm n) :=
  ZT.ofNat (two*request s one τ h p x)+ZT.ofNat (scalarAt u x)*g.val p x+v.val p x

theorem uniform_fees (g v : ZB) (p x m : PTm n) (l b : ZT n)
    (f : Γ ⊢[PRAAx] zle (l+b) (allowance s τ h u g v p x)) :
    Γ ⊢[PRAAx] fees s P τ h u (uniform g P) (uniform v P) p x m
      (scaled (scalarAt P x) l) (scaled (scalarAt P x) b) := by
  dsimp only [fees]
  unfold allowance at f
  ipra_enter [_hi] with [f] using [ZT.subst_add,ZT.subst_ofNat,ZT.subst_mul,ZB.subst_val,
    subst_scalarAt,subst_request,subst_scaled,TerminalNewtonPrefix.subst_zle]
  ipra_scope i sh Δ shifting [p,x]
  exact scaled_bound _ _ _ _ _ _ _ _ _ _ (request_scale s P τ h p' x')
    (uniform_at g P i p' x') (uniform_at v P i p' x') f

#print axioms request_scale
#print axioms uniform_fees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
