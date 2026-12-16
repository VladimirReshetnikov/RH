import IPRADerivations.Foundations.ResidueWords
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeWord

/-! # Pack an array of short lattice vectors

The same metric and bound apply to every entry. Each vector occupies
m digits, so a list of L vectors uses mL digits. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X Y Z m T q i : PTm n}

open LeanProofs.IPRA.Foundations.ResidueWords (code code_lt same_digit subst_code)
open RationalSymmetricFactorization (subst_symmetric subst_positivePivots)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)

variable {D : PTm 2} {L x y : PTm n}

def entry (D : PTm 2) : PTm 2 :=
  word (inst2 D (var 0) (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def series (D : PTm 2) (L x m q : PTm n) :=
  code (entry D) L (pairT x (pairT m q)) (pw q m)

def short (D : PTm 2) (L x G m T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    ball (Syn.shift G) (inst2 D (var 0) (Syn.shift x)) (Syn.shift m) (Syn.shift T))

def same (D : PTm 2) (L x y m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    matEq (inst2 D (var 0) (Syn.shift x)) (inst2 D (var 0) (Syn.shift y)) (Syn.shift m) one)

ipra_subst series [subst_code]
ipra_subst short [Syn.subst_shift,Syn.shift_subst,subst_ball]
ipra_subst same [Syn.subst_shift,Syn.shift_subst,subst_matEq]

theorem entry_at (D : PTm 2) (i x m q : PTm n) :
    Γ ⊢[PRAAx] inst2 (entry D) i (pairT x (pairT m q)) ≐ word (inst2 D i x) m q := by
  ipra_eval [entry,subst_word]
  change Γ ⊢[PRAAx] word (inst2 D i (fstT (pairT x (pairT m q)))) m q ≐ _
  ipra_rw [fst_pair x _] using [subst_word,subst_inst2]

theorem series_lt (D : PTm 2) (L x m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (series D L x m q) (pw q (m*L)) :=
  lt_congr (.eqRefl _) (by ipra_pow_eq)
    (code_lt (entry D) L (pairT x (pairT m q)) (pw_one_le hq m))

theorem series_at (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] series D L x m q ≐ series D L y m q) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] word (inst2 D i x) m q ≐ word (inst2 D i y) m q := by
  have hx := entry_at (Γ := Γ) D i x m q
  have hy := entry_at (Γ := Γ) D i y m q
  have e := same_digit (pw_one_le hq m) eq hi
    (lt_congr hx.eqSymm (.eqRefl _) (word_lt _ _ hq))
    (lt_congr hy.eqSymm (.eqRefl _) (word_lt _ _ hq))
  exact hx.eqSymm.eqTrans (e.eqTrans hy)

theorem series_injective (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (hq : Γ ⊢[PRAAx] le one q)
    (small : Γ ⊢[PRAAx] lt (num 4*T) (q*q))
    (hx : Γ ⊢[PRAAx] short D L x G m T) (hy : Γ ⊢[PRAAx] short D L y G m T)
    (eq : Γ ⊢[PRAAx] series D L x m q ≐ series D L y m q) :
    Γ ⊢[PRAAx] same D L x y m := by
  unfold same
  ipra_enter [hi] with [sg,pg,ig,hq,small,eq] using
    [subst_symmetric,subst_positivePivots,subst_integerMatrix,subst_series,subst_matEq]
  exact word_injective sg pg ig hq small (hx.allOpen.wk.impE hi) (hy.allOpen.wk.impE hi)
    (series_at hq eq hi)

#print axioms series_lt
#print axioms series_injective

end LeanProofs.IPRA.Analysis.RationalLatticeBox
