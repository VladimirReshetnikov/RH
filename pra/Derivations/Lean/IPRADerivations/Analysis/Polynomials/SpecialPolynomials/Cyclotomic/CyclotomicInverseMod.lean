import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicAdjointMod
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTargetMod
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicGramFrame

/-! # The cleared unitary identity depends only on the residues

The rows of the left factor use the full power-basis action. The
right factor reads the constant column of its adjoint. Congruence
of the stored coefficients controls both, without cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.QBody
  (congr_of_eq congr_symm congr_trans product_mod product rectMod subst_rectMod
    basisColumn subst_basisColumn qt_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_adjoint_mod (A B : QBody) (order size : PTm 2) (P U V x y p q K r j : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (ho' : Γ ⊢[PRAAx] inst2 order zero y ≐ P) (hu' : Γ ⊢[PRAAx] inst2 size zero y ≐ U)
    (hr : Γ ⊢[PRAAx] lt r (U*phi P)) (hj : Γ ⊢[PRAAx] lt j U)
    (e : Γ ⊢[PRAAx] rectMod A B K (U*U) (phi P) (pairT p x) (pairT q y)) :
    Γ ⊢[PRAAx] QBody.congr
      ((source (adjoint A order size)).cell r j (pairT p (frameArgs P V U x)))
      ((source (adjoint B order size)).cell r j (pairT q (frameArgs P V U y))) K := by
  have d := ZB.rowMajor_index U (phi P) r hr
  have read (X : QBody) (z t : PTm n) :=
    qt_trans ((source X).cell_congr (pairT t (frameArgs P V U z)) d.andE₂.andE₂ (.eqRefl j))
      (source_at X P V U z t _ j _ d.andE₂.andE₁)
  exact congr_trans (congr_of_eq hk (read _ x p))
    (congr_trans (adjoint_mod A B order size P U x y p q K _ j _ hk ho hu ho' hu' d.andE₁ hj e)
      (congr_symm (congr_of_eq hk (read _ y q))))

theorem inverse_columns_mod (A B : QBody) (order size : PTm 2) (a b c : ZT n)
    (P U V x y p q K : PTm n) (hk : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] le one P)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (ho' : Γ ⊢[PRAAx] inst2 order zero y ≐ P) (hu' : Γ ⊢[PRAAx] inst2 size zero y ≐ U)
    (e : Γ ⊢[PRAAx] rectMod A B K (U*U) (phi P) (pairT p x) (pairT q y))
    (h : Γ ⊢[PRAAx] inverseColumns A (adjoint A order size) a b c P U V x K p) :
    Γ ⊢[PRAAx] inverseColumns B (adjoint B order size) a b c P U V y K q := by
  unfold inverseColumns basisColumn
  ipra_enter [hj,hr] with [hk,hp,ho,hu,ho',hu',e] using
    [subst_inst2,subst_rectMod,subst_pairT,frameArgs,phi,liftZ]
  have w := h.allImpOpen.allImpOpen
  simp only [List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.shift,Syn.subst_var,phi,subst_ap2,
    frameArgs,subst_pairT,PTm.subst_mul,PTm.subst_add,PTm.subst_zero,liftZ] at w
  refine congr_trans (congr_symm ?_) w
  refine product_mod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk ?_ ?_
  · ipra_enter [ht] with [hk,hp,hr,e] using [subst_rectMod,subst_pairT,frameArgs,phi]
    exact target_mod A B _ _ _ _ _ _ _ _ _ _ hk hp hr ht e
  · ipra_enter [ht] with [hk,ho,hu,ho',hu',hj,e] using [subst_inst2,subst_rectMod,subst_pairT,frameArgs,phi]
    exact source_adjoint_mod A B order size _ _ _ _ _ _ _ _ _ _ hk ho hu ho' hu' ht hj e

#print axioms source_adjoint_mod
#print axioms inverse_columns_mod

end LeanProofs.IPRA.Analysis.CyclotomicFrame
