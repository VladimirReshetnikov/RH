import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegral

/-! Integer reading of a rational coordinate with known denominator.
The two numerator parts need not be reduced. It suffices to give a
residue for their signed difference and prove that residue vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNumerator

open_ipra
open LeanProofs.IPRA.Analysis
open RationalIntegerNormalization (normalize normalize_integer)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianTranslatedNonconstant (recode)
open SourceCoefficientReductionSignedScalar (signed signed_congr recode_code)
open SpreadNeighborIntegral (integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reads (q D a b r : PTm n) :=
  (recode q ≐ embed (normalize (⟨a,b⟩ : ZT n) D)) ⋏ (rem a D ≐ rem (b+r) D)

ipra_subst reads [ZT.subst]

theorem integer_of_signed {q a b : PTm n} (e : Γ ⊢[PRAAx] recode q ≐ signed a b) :
    Γ ⊢[PRAAx] integer q := by
  have parts : Γ ⊢[PRAAx] fstT (fstT (recode q)) ≐ pairT (monus a b) (monus b a) :=
    (congrFst ((congrFst e).eqTrans ((fst_pair _ _).eqTrans (recode_code _)))).eqTrans (fst_pair _ _)
  refine e.eqTrans (signed_congr ?_)
  ipra_rw* [parts,fst_pair,snd_pair]
  ipra_lc -natEq (monus_max (Γ := Γ) a b)

theorem value (a b D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] rem a D ≐ rem b D) :
    Γ ⊢[PRAAx] ZT.eq (⟨a,b⟩ : ZT n) (ZT.ofNat D * (⟨quo a D,quo b D⟩ : ZT n)) := by
  have ha : Γ ⊢[PRAAx] a ≐ D*quo a D + rem a D := (div_mod_at (Common.pos_of_one_le hd)).andE₁
  have hb : Γ ⊢[PRAAx] b ≐ D*quo b D + rem b D := (div_mod_at (Common.pos_of_one_le hd)).andE₁
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZT.toZ]
  ipra_lc natEq ha - natEq hb + natEq e

theorem integral {q D a b r : PTm n} (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] reads q D a b r) (z : Γ ⊢[PRAAx] rem r D ≐ zero) :
    Γ ⊢[PRAAx] integer q := by
  have u : Γ ⊢[PRAAx] rem a D ≐ rem b D := h.andE₂.eqTrans
    ((rem_add_congr (Common.pos_of_one_le hd) (.eqRefl _) (z.eqTrans (rem_zero _).eqSymm)).eqTrans
      (congrAp2 remF (add_zero _) (.eqRefl _)))
  exact integer_of_signed (h.andE₁.eqTrans (embed_congr (normalize_integer _ _ _ hd (value a b D hd u))))

#print axioms integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNumerator
