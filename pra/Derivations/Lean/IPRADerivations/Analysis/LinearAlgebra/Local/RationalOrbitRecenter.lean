import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitWords
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenteredInjection

/-! # Changing the radius of a centered word

An accepted column fits in any box containing the norm cutoff.
Encoding it there and returning to the original box recovers its word. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnSearch (read read_integer count index subst_read subst_index)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C t R H J k : PTm n}

def recenter (d H J k : PTm n) := index (read d H k) d J

ipra_subst recenter [subst_index,subst_read]

def recenterOn (d H J : PTm 1) : PTm 2 :=
  recenter (inst1 d (var 1)) (inst1 H (var 1)) (inst1 J (var 1)) (var 0)

theorem recenterOn_at (d H J k : PTm 1) :
    inst2 (recenterOn d H J) k (var 0) = recenter d H J k := by
  simp only [inst2,recenterOn,subst_recenter,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem recenter_accepted (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] lt k (count d H))
    (h : Γ ⊢[PRAAx] orbitWord E e d D C t H k ≐ one)
    (ht : Γ ⊢[PRAAx] le t (pw R d)) (wide : Γ ⊢[PRAAx] le (C * R) J) :
    let j := recenter d H J k
    Γ ⊢[PRAAx] lt j (count d J) ⋏ (orbitWord E e d D C t J j ≐ one) ⋏
      (recenter d J H j ≐ k) := by
  have ok := accepted_index (D := D) alg base ie (read_integer d H k) hd h ht wide
  exact .andI ok.andE₁ (.andI ok.andE₂.andE₁
    (unique_index (read_integer d J (recenter d H J k)) hk ok.andE₂.andE₂))

#print axioms subst_recenter
#print axioms recenterOn_at
#print axioms recenter_accepted

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
