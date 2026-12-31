import IPRADerivations.Algebra.QuadraticResiduePacking
import IPRADerivations.Foundations.BlockCoordinates
import IPRADerivations.Core.Tactic

/-! # A bounded label for two quadratic matrices

Each matrix contributes two residues per entry. A pair of M by N
matrices therefore occupies 4NM base-K digits. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Foundations.BlockCoordinates (unpack_label)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packPair (A B : QBody) (K M N x : PTm n) :=
  packResidues A K M N x * pw K (M*N+M*N) + packResidues B K M N x

ipra_subst packPair [subst_packResidues,pw,subst_ap2]

theorem pack_pair_bound (A B : QBody) (K M N x : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] lt (packPair A B K M N x) (pw K (num 4*N*M)) := by
  have h := Order.mul_add_lt_mul (pack_residues A K M N x hk).andE₁
    (pack_residues B K M N x hk).andE₁
  refine lt_congr (.eqRefl _) ((pw_add K (M*N+M*N) (M*N+M*N)).eqSymm.eqTrans ?_) h
  exact congrAp2 powF (by ipra_ring) (.eqRefl K)

theorem pack_pair_iff (A B C D : QBody) (K M N x y : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (packPair A B K M N x ≐ packPair C D K M N y)
      (rectMod A C K M N x y ⋏ rectMod B D K M N x y) := by
  have l := pack_residues_iff A C K M N x y hk
  have r := pack_residues_iff B D K M N x y hk
  refine .iffI ?_ ?_
  · ipra_enter [e] with [hk,l,r]
    have d := unpack_label (pack_residues B K M N x hk).andE₁
      (pack_residues D K M N y hk).andE₁ e
    exact .andI (l.iffMp d.andE₁) (r.iffMp d.andE₂)
  ipra_enter [h] with [l,r]
  exact congrAdd (congrMul (l.iffMpr h.andE₁) (.eqRefl _)) (r.iffMpr h.andE₂)

#print axioms subst_packPair
#print axioms pack_pair_bound
#print axioms pack_pair_iff

end LeanProofs.IPRA.QBody
