import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.RuntimePermutationWords
import IPRADerivations.Probability.ProductSplit
import IPRADerivations.Core.RewriteTactics

/-! # A single varying digit in a grid word

The low word l fills positions below i. The middle digit j can
vary independently of l and the high word h. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd pair_lt)
open LeanProofs.IPRA.Probability.ProductPower (dg_low)
open LeanProofs.IPRA.Probability.ProductSplit (dg_high)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L i l j k : PTm n}

theorem word_mid (h : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hl : Γ ⊢[PRAAx] lt l (pw L i)) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] digit L ((h*L+j)*pw L i+l) i ≐ j :=
  (congrAp2 remF (pair_fst (i := h*L+j) (Common.pos_of_one_le (pw_one_le hL i)) hl)
    (.eqRefl L)).eqTrans (pair_snd (Common.pos_of_one_le hL) hj)

theorem word_low (h j l : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hk : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] digit L ((h*L+j)*pw L i+l) k ≐ digit L l k :=
  dg_low (a := h*L+j) (u := l) (Common.pos_of_one_le hL) hk

theorem word_high (h : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hl : Γ ⊢[PRAAx] lt l (pw L i)) (hj : Γ ⊢[PRAAx] lt j L) (hk : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] digit L ((h*L+j)*pw L i+l) k ≐ digit L h (monus k (succ i)) := by
  have fit : Γ ⊢[PRAAx] lt (j*pw L i+l) (pw L (succ i)) :=
    lt_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_succ L i).eqSymm) (pair_lt hj hl)
  have split : Γ ⊢[PRAAx] (h*L+j)*pw L i+l ≐ h*pw L (succ i)+(j*pw L i+l) := by
    ipra_rw [pw_succ L i]
    ipra_ring
  have place := congrAp2 powF (eq_add_of_le hk) (.eqRefl L)
  exact (congrAp2 remF (congrAp2 quoF split place) (.eqRefl L)).eqTrans
    (dg_high (i := h) (l := monus k (succ i)) (Common.pos_of_one_le hL) fit)

#print axioms word_mid
#print axioms word_low
#print axioms word_high

end LeanProofs.IPRA.Analysis.ResidueGrid
