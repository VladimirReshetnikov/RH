import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomBasis

/-! # Alternating weights of block triangular matrices

A positive Hom dimension for the upper block and a nonempty split basis
for the lower block suffice. The upper block need not be semisimple.
The scalar system controls the changes of variable in each lift stage. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FrameMoments
  (alternatingProduct subst_alternatingProduct history_power cancel_lifts finalWeights subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p N m t d b k A D T B w z y x X i : PTm n} {U S R I : PTm 2} {f : ZB}

def homLevel (f : ZB) (p N d A B X x : PTm n) :=
  Fm.all (pw (pw (Syn.shift p) (Syn.shift d)) (var 0) ≐
    homCount (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift A) (Syn.shift B) ⟶
    ZT.eq (f.val (Syn.shift X) (Syn.shift x))
      (alternatingProduct (pw (Syn.shift p) (Syn.shift d)) (pred (var 0))))

ipra_subst homLevel [Syn.shift_subst,Syn.subst_shift,subst_homCount,ZT.subst_eq,ZB.subst_val,
  subst_alternatingProduct]

theorem homLevel_at (h : Γ ⊢[PRAAx] homLevel f p N d A B X x)
    (e : Γ ⊢[PRAAx] pw (pw p d) i ≐ homCount p N d A B) :
    Γ ⊢[PRAAx] ZT.eq (f.val X x) (alternatingProduct (pw p d) (pred i)) := by
  ipra_elim h at i with [e] using [homLevel,subst_homCount,ZT.subst_eq,ZB.subst_val,
    subst_alternatingProduct]

theorem cancel_hom_levels (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k)
    (hc : Γ ⊢[PRAAx] rowChart S p d B z) (hs : Γ ⊢[PRAAx] scalarSystem S I p d B z)
    (a : Γ ⊢[PRAAx] homCount p m d D B ≐ pw (pw p d) b)
    (e : Γ ⊢[PRAAx] splitBasis U S R p d t k T B w z y)
    (h : Γ ⊢[PRAAx] Fm.all (let s := fun u : PTm n => Syn.shift u
      lt (var 0) (size (s p) (s m) (s t)) ⟶ homLevel f (s p) (s N) (s d)
        (triangular (s p) (s N) (s m) (s t) (s D) (var 0) (s T)) (s B) (var 0) (s x))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum (size p m t) x) (ZT.ofNat zero) := by
  have h1 := le_trans Common.one_le_two hp
  have hq := pw_one_le h1 d
  have stages := map_steps hp hs a e.andE₂.andE₁
  refine cancel_lifts (le_trans hp (le_base_pw hd)) (pw_one_le (pw_one_le h1 m) d) hk
    (kernel_stages hp (coset_kernel_steps hq hb stages)) ?_
  unfold finalWeights
  ipra_enter [hx] with [hp,hq,stages,hn,hc,e] using [subst_cosetSteps,subst_rowChart,subst_splitBasis,
    subst_size,subst_liftData,subst_mapData,subst_height,ZT.subst_eq,ZB.subst_val,subst_alternatingProduct]
  have u := history_power hq (coset_history hq stages) (le_refl _) hx
  have v := triangular_count (Syn.shift D) (var 0) (le_trans Common.one_le_two hp) hn (coordinates_of_splitBasis hp hc e)
  exact homLevel_at (h.allOpen.wk.impE hx) (u.eqTrans v)

#print axioms homLevel_at
#print axioms cancel_hom_levels

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
