import IPRADerivations.Algebra.QuadraticFrameCancellation
import IPRADerivations.Algebra.QuadraticTensorNorm

/-! # Reading one coefficient of a norm in a quadratic extension

Apply a linear functional to the expansion of
(A + Bω)(Ā + B̄ω⁻¹). It suffices to know its values on
1, ω, ω⁻¹ and ωω⁻¹. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem QBody.congr_add {A B C D : QT n} {K : PTm n} (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] QBody.congr A B K) (g : Γ ⊢[PRAAx] QBody.congr C D K) :
    Γ ⊢[PRAAx] QBody.congr (QT.add A C) (QT.add B D) K := by
  have aux {a b c d : ZT n} (u : Γ ⊢[PRAAx] remainder a K ≐ remainder b K)
      (v : Γ ⊢[PRAAx] remainder c K ≐ remainder d K) :
      Γ ⊢[PRAAx] remainder (a+c) K ≐ remainder (b+d) K :=
    (remainder_add K a c hk).eqTrans ((congrAp2 remF (congrAdd u v) (.eqRefl K)).eqTrans
      (remainder_add K b d hk).eqSymm)
  exact .andI (aux h.andE₁ g.andE₁) (aux h.andE₂ g.andE₂)

namespace Algebra.QuadraticTensorNorm

open LeanProofs.IPRA.QBody (congr_trans congr_of_eq congr_add congr_scale)

def expansion (T : PTm n) (A B : QT n) (u v w r : ZT n) :=
  let m := QT.mul (-ZT.ofNat T) (ZT.ofNat one)
  let c := QT.conj (ZT.ofNat one)
  QT.add (QT.add (scale u (m A (c A))) (scale w (m A (c B))))
    (QT.add (scale v (m B (c A))) (scale r (m B (c B))))

theorem expansion_eq (T : PTm n) (A B : QT n) (u v w r : ZT n)
    (hw : Γ ⊢[PRAAx] ZT.eq (v+w) u) (hr : Γ ⊢[PRAAx] ZT.eq r u) :
    Γ ⊢[PRAAx] QT.eqFm (expansion T A B u v w r)
      (QT.add (scale u (constantTerm T A B)) (scale v (linearTerm T A B))) := by
  refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp only [expansion,constantTerm,linearTerm,scale,QT.mul,QT.add,QT.sub,ZT.toZ_mul,
      ZT.toZ_add,ZT.toZ_sub,ZT.toZ_eq hr,← ZT.toZ_eq hw] <;> ring

theorem read_norm (T K : PTm n) (A B : QT n) (u v w r e : ZT n)
    (hk : Γ ⊢[PRAAx] le one K) (hw : Γ ⊢[PRAAx] ZT.eq (v+w) u) (hr : Γ ⊢[PRAAx] ZT.eq r u)
    (h : Γ ⊢[PRAAx] normValue T K A B e) :
    Γ ⊢[PRAAx] QBody.congr (expansion T A B u v w r) (QT.ofInt (e*u)) K := by
  refine congr_trans (congr_of_eq hk (expansion_eq T A B u v w r hw hr))
    (congr_trans (congr_add hk (congr_scale u hk h.andE₁) (congr_scale v hk h.andE₂))
      (congr_of_eq hk (.andI ?_ ?_))) <;> apply ZT.derive <;>
    simp [QT.add,scale,QT.ofInt,QT.zero,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_natLit,_root_.mul_comm]

#print axioms QBody.congr_add
#print axioms expansion_eq
#print axioms read_norm

end Algebra.QuadraticTensorNorm
end LeanProofs.IPRA
