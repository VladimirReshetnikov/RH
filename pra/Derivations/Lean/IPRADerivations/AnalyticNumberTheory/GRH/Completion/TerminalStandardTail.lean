import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardElement
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeExponentSupport

/-! Above the far cutoff the original positive gain is zero, including
at the level prime. Its signed floor is nonpositive. The standard basis
therefore suffices whenever the original four lists are integral and
the combined gamma and volume charge is nonnegative on each row. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardTail

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open PolynomialBisection (zle_scale_cancel)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEffectivePrice (due)
open TerminalGainRounding (floor floor_bounds subst_floor)
open TerminalIndexEffective (request)
open TerminalLocalCompanion (rows)
open TerminalNewtonPrefix (subst_zle subst_val)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalPrimeExponentSupport (positive_zero_after_far)
open TerminalStandardBasis (simple)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData)

def valid (x : PTm n) :=
  le one (scalarAt s.conductor x) ⋏ le one (scalarAt s.near x) ⋏
    le (scalarAt s.near x) (scalarAt s.far x) ⋏ le one (scalarAt s.base x) ⋏
    dvd (scalarAt s.conductor x*scalarAt s.far x) (scalarAt s.base x) ⋏
    le one (scalarAt s.baseLogDen x)

ipra_subst valid [subst_scalarAt,dvd]

theorem nonpositive (p x : PTm n)
    (ok : Γ ⊢[PRAAx] valid s x) (late : Γ ⊢[PRAAx] le (scalarAt s.far x) p) :
    Γ ⊢[PRAAx] zle (s.rounded.val p x) (ZT.ofNat zero) := by
  unfold valid at ok
  ipra_rcases ok as ⟨hQ,hx,hN,hb,div,hF⟩
  have hz := positive_zero_after_far s p x hQ hx hN hb div late
  have hd : Γ ⊢[PRAAx] le one (inst2 s.divisor p x) := by
    rw [s.divisor_at]
    exact Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (factorial_positive _))
      (Common.one_le_mul _ _ hF hF)
  have read : s.rounded.val p x = floor (s.signed.val p x) (inst2 s.divisor p x) :=
    subst_floor ![p,x] ⟨s.signed.pos,s.signed.neg⟩ s.divisor
  have sign : Γ ⊢[PRAAx] zle (s.signed.val p x) (ZT.ofNat zero) :=
    le_congr ((add_zero _).eqTrans hz).eqSymm (.eqRefl _) (zero_le _)
  rw [read]
  apply zle_scale_cancel hd
  ipra_zle zsl sign + zsl (floor_bounds (s.signed.val p x) _ hd).andE₁

variable (P τ h r u : PTm 1) (G V : ZB)

def credit (p x m : PTm n) :=
  let y := pairT (Syn.shift p) (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift m) ⟶ zle (ZT.ofNat zero)
    (ZT.ofNat (scalarAt u (Syn.shift x))*G.val (var 0) y+V.val (var 0) y))

ipra_subst credit [Syn.subst_shift,Syn.shift_subst,subst_zle,ZT.subst_add,ZT.subst_mul,
  ZT.subst_ofNat,subst_val,subst_scalarAt]

private theorem clear (a b c : PTm n) (y g z : ZT n)
    (d : Γ ⊢[PRAAx] zle y (ZT.ofNat zero))
    (pay : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat c*g+z)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat a*y-(ZT.ofNat b+ZT.ofNat c*g+z)) (ZT.ofNat zero) := by
  refine zle_of_comb (𝔞 a*zsl d + zsl pay + 𝔞 b) ?_ (by znn)
  simp only [zsl_def,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_ofNat,Q.mk_zero,map_zero]
  ring

theorem paid (p x A m : PTm n)
    (ok : Γ ⊢[PRAAx] valid s x) (late : Γ ⊢[PRAAx] le (scalarAt s.far x) p)
    (int : Γ ⊢[PRAAx] integralMatrix p A m)
    (fees : Γ ⊢[PRAAx] credit u G V p x m) :
    Γ ⊢[PRAAx] simple s P τ h r u G V p x A m := by
  have d := nonpositive s p x ok late
  refine .andI int ?_
  ipra_enter [hi] with [d] using [subst_zle,subst_val,ZT.subst_ofNat]
  exact clear _ _ _ _ _ _ d (fees.allOpen.wk.impE hi)

theorem original (a : TerminalCorrectedGram.Data n) (p x t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (ok : Γ ⊢[PRAAx] valid s x) (late : Γ ⊢[PRAAx] le (scalarAt s.far x) p)
    (f : Γ ⊢[PRAAx] rows p a.F a.degree) (d : Γ ⊢[PRAAx] rows p a.D a.degree)
    (g : Γ ⊢[PRAAx] rows p a.G a.degree) (z : Γ ⊢[PRAAx] rows p a.Z a.degree)
    (fees : Γ ⊢[PRAAx] credit u G V p x a.degree) :
    Γ ⊢[PRAAx] simple s P τ h r u G V p x (a.A t) a.degree :=
  paid s P τ h r u G V p x _ _ ok late
    (TerminalStandardProduct.original a p t hp hm f d g z) fees

#print axioms nonpositive
#print axioms original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardTail
