import IPRADerivations.Algebra.HermitianForms
import IPRADerivations.Algebra.TraceForm
import IPRADerivations.DiophantineNumberTheory.BinaryQuadraticForms.QuadraticForm
import IPRADerivations.DiophantineNumberTheory.BinaryQuadraticForms.SplitRoot

/-! # Norm and discriminant in the basis satisfying ω² = ω − T -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.BinaryQuadraticForms

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelSplitRoot (formConstant form_constant_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem conjugate_norm (t T M : PTm n) (z : QT n)
    (read : Γ ⊢[PRAAx] t ≐ T)
    (hn : Γ ⊢[PRAAx] ZT.eq (PrincipalLevelQuadraticForm.norm (ZT.ofNat t) z.re z.im) (ZT.ofNat M)) :
    Γ ⊢[PRAAx] ZT.eq (HermitianForms.norm (-ZT.ofNat T) (ZT.ofNat one)
      (QT.conj (ZT.ofNat one) z)) (ZT.ofNat M) := by
  ipra_lc [HermitianForms.norm,QT.conj,PrincipalLevelQuadraticForm.norm]
    ZT.toZ_eq hn - ZT.toZ Γ (ZT.sq z.im) * natEq read

theorem discriminant_eq (d : PTm n) (hd : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] ZT.eq (TraceForm.disc (-ZT.ofNat (formConstant d)) (ZT.ofNat one)) (-ZT.ofNat d) := by
  ipra_lc [TraceForm.disc] natEq (form_constant_eq d hd)

#print axioms conjugate_norm
#print axioms discriminant_eq

end LeanProofs.IPRA.DiophantineNumberTheory.BinaryQuadraticForms
