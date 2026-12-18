import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskEnumeration
import IPRADerivations.Combinatorics.UniformClassSelection

/-! # Coordinate coverage for a prefix of equal-sized classes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds)
open LeanProofs.IPRA.Foundations.BoundedClasses

variable {n : ℕ} {Γ : List (Fm PTm n)} {E A D : PTm 3} {N R z h C : PTm n}

theorem prefix_included (u : Γ ⊢[PRAAx] uniform E A D N h z) (hr : Γ ⊢[PRAAx] le R (size E N z)) :
    let t := data N R z
    Γ ⊢[PRAAx] included (prefixTest E) (pack E A) (h*R) t t := by
  dsimp only [included]
  ipra_enter [hi] with [u,hr] using [subst_uniform,subst_size,subst_data,subst_inst2]
  exact prefix_hit (pack_spec u hr hi).andE₂.andE₂

theorem prefix_covered (R : PTm n) (u : Γ ⊢[PRAAx] uniform E A D N h z) :
    let t := data N R z
    Γ ⊢[PRAAx] covered (prefixTest E) (pack E A) (unpack E D) (h*R) N t t := by
  dsimp only [covered]
  ipra_enter [hi,hsel] with [u] using [subst_uniform,subst_data,subst_inst2]
  exact unpack_spec u hi (prefix_read hsel)

theorem prefix_packing (u : Γ ⊢[PRAAx] uniform E A D N h z)
    (hr : Γ ⊢[PRAAx] le (C*num 4) (size E N z)) :
    let t := data N (C*num 4) z
    let J := h*C*num 4
    let p := pack E A
    let q := unpack E D
    Γ ⊢[PRAAx] embeds p q J N t ⋏ included (prefixTest E) p J t t ⋏
      covered (prefixTest E) p q J N t t := by
  dsimp only
  ipra_rw [mul_assoc h C (num 4)] using [subst_embeds,subst_included,subst_covered]
  exact .andI (embeds_pack u hr) (.andI (prefix_included u hr) (prefix_covered _ u))

#print axioms prefix_packing

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
