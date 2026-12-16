import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameWords
import IPRADerivations.Foundations.ResidueAgreement

/-! # Recover the arrays and the three residue lists from a frame color

The product and shared arrays are compared by rational equality of
their columns. The three remaining lists are compared modulo the
respective index bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 10800

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.ResidueWords (code code_lt same_digit same_rem subst_code)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open FrameColors (args subst_args mask mask_at radius subst_radius)

open LeanProofs.IPRA.Foundations.ResidueWords (agree_of_code)
open LeanProofs.IPRA.Foundations
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
namespace FrameWords

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameWords} {K : PTm 2}
variable {G N i k x b n j f : PTm q}

def near (C : FrameWords) (i x G b n f : PTm q) :=
  short C.products (n*n) (pairT i x) G (two*f) (radius b (num 134*n) f) ⋏
    short C.shared (n*n) (pairT i x) G (two*f) (radius b (num 182*pw n two) f)

def matchesFrame (C : FrameWords) (i k x b n j f : PTm q) :=
  let z := pairT i x
  let y := pairT k x
  let Q := index b n f
  inst2 C.cellRank i x ≐ inst2 C.cellRank k x ⋏
    same C.products (n*n) z y (two*f) ⋏
    ResidueWords.agree C.lift n z y Q ⋏
    ResidueWords.agree C.residue n z y (pw Q j) ⋏
    same C.shared (n*n) z y (two*f) ⋏
    ResidueWords.agree C.isotropic (n*n) z y Q

ipra_subst near [subst_short,subst_radius]
ipra_subst matchesFrame [subst_same,ResidueWords.subst_agree,subst_index]

theorem read (sg : Γ ⊢[PRAAx] symmetric G (two*f)) (pg : Γ ⊢[PRAAx] positivePivots G (two*f))
    (ig : Γ ⊢[PRAAx] integerMatrix G (two*f)) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n)
    (hi : Γ ⊢[PRAAx] C.near i x G b n f) (hk : Γ ⊢[PRAAx] C.near k x G b n f)
    (eq : Γ ⊢[PRAAx] C.colors.same i k (args x b n j f)) :
    Γ ⊢[PRAAx] C.matchesFrame i k x b n j f := by
  have pos : Γ ⊢[PRAAx] le one b := le_trans (by ipra_le!) hb
  have Q : Γ ⊢[PRAAx] le one (index b n f) := pw_one_le pos _
  unfold FrameColors.same at eq
  ipra_rcases eq as ⟨cell,prod,lift,res,shared,iso⟩
  refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_))))
  · exact (rank_at C i x b n j f).eqSymm.eqTrans (cell.eqTrans (rank_at C k x b n j f))
  · exact series_injective sg pg ig (pw_one_le pos _) (FrameColors.product_gap hb hf hn)
      hi.andE₁ hk.andE₁ ((products_at C i x b n j f).eqSymm.eqTrans
        (prod.eqTrans (products_at C k x b n j f)))
  · exact agree_of_code Q ((lift_at C i x b n j f).eqSymm.eqTrans (lift.eqTrans (lift_at C k x b n j f)))
  · exact agree_of_code (pw_one_le Q j) ((residue_at C i x b n j f).eqSymm.eqTrans
      (res.eqTrans (residue_at C k x b n j f)))
  · exact series_injective sg pg ig (pw_one_le pos _) (FrameColors.shared_gap hb hf hn)
      hi.andE₂ hk.andE₂ ((short_at C i x b n j f).eqSymm.eqTrans
        (shared.eqTrans (short_at C k x b n j f)))
  · exact agree_of_code Q ((isotropic_at C i x b n j f).eqSymm.eqTrans
      (iso.eqTrans (isotropic_at C k x b n j f)))

#print axioms read

end FrameWords
end LeanProofs.IPRA.Analysis.RationalLatticeBox
