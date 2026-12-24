import IPRADerivations.Core.BindTactic
import IPRADerivations.Algebra.FiniteAlgebra.CyclicConvolution
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialSquare

/-! # Binomial products in a cyclic algebra

At a fixed output coordinate c, form the table of all products
Fᵢ Gⱼ. The transform of its antidiagonal of degree m has terms
binom(m,i) Fᵢ G_{m−i}. It is symmetric in the two input families. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicBinomial

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis
open RationalBinomial (transform subst_transform transform_reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d c : PTm n}

def coord (d X Y c : PTm n) := rationalCoordinate (cyclicTensor d) d X Y c
ipra_subst coord [subst_rationalCoordinate,subst_cyclicTensor]

theorem coord_congr {X Y U V : PTm n} (h : Γ ⊢[PRAAx] X ≐ U) (k : Γ ⊢[PRAAx] Y ≐ V) :
    Γ ⊢[PRAAx] coord d X Y c ≐ coord d U V c := by
  ipra_congr_app coord [.eqRefl d,h,k,.eqRefl c] using [subst_coord]

theorem coord_comm (X Y : PTm n) (hc : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] coord d X Y c ≐ coord d Y X c :=
  ipra_chain [← rational_product_at (cyclicTensor d) d X Y c hc,
    entry_congr (cyclic_product_comm d X Y) (.eqRefl c),
    rational_product_at (cyclicTensor d) d Y X c hc]

def args (d c x y : PTm n) := pairT (pairT d c) (pairT x y)
ipra_subst args [subst_pairT]

def grid (f g : PTm 2) : PTm 3 :=
  let a : PTm 3 := fstT (var 2)
  let b : PTm 3 := sndT (var 2)
  coord (fstT a) (inst2 f (var 0) (fstT b)) (inst2 g (var 1) (sndT b)) (sndT a)

theorem grid_at (f g : PTm 2) (d c x y i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (grid f g) i j (args d c x y) ≐
      coord d (inst2 f i x) (inst2 g j y) c := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,args d c x y] (grid f g) ≐ _
  simp only [grid,args,subst_coord,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val]
  have a := fst_pair (Γ := Γ) (pairT d c) (pairT x y)
  have b := snd_pair (Γ := Γ) (pairT d c) (pairT x y)
  ipra_congr_app coord [a.fstE,congrInst2 f (.eqRefl i) b.fstE,
    congrInst2 g (.eqRefl j) b.sndE,a.sndE] using [subst_coord]

def diagonal (f g : PTm 2) : PTm 2 :=
  inst3 (grid f g) (var 0) (monus (fstT (var 1)) (var 0)) (sndT (var 1))

theorem diagonal_at (f g : PTm 2) (d c m x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (diagonal f g) i (pairT m (args d c x y)) ≐
      coord d (inst2 f i x) (inst2 g (monus m i) y) c := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT m (args d c x y)] (diagonal f g) ≐ _
  simp only [diagonal,subst_inst3,PTm.subst_monus,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val]
  exact (congrInst3 (grid f g) (.eqRefl i) (congrMonus (fst_pair _ _) (.eqRefl i))
    (snd_pair _ _)).eqTrans (grid_at f g d c x y i _)

def product (f g : PTm 2) (d c m x y : PTm n) :=
  transform (diagonal f g) m (pairT m (args d c x y))
ipra_subst product [subst_transform,subst_pairT,subst_args]

theorem product_comm (f g : PTm 2) (m x y : PTm n) (hc : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] product f g d c m x y ≐ product g f d c m y x := by
  refine transform_reflect _ _ _ _ _ ?_
  ipra_bind i hi with [hc] shifting [d,c,m,x,y] using [subst_pairT,subst_args]
  exact ipra_chain [diagonal_at f g d' c' m' x' y' i, coord_comm _ _ hc,
    coord_congr (.eqRefl _) (congrInst2 f (Common.monus_monus_of_le (Order.le_of_lt_succ hi)).eqSymm
      (.eqRefl x')), ← diagonal_at g f d' c' m' y' x' (monus m' i)]

#print axioms coord_congr
#print axioms coord_comm
#print axioms grid_at
#print axioms diagonal_at
#print axioms product_comm

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicBinomial
