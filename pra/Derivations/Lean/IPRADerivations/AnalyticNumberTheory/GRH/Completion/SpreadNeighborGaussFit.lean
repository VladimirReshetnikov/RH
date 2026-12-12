import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussSamples

/-! The autocorrelation comparisons can now be checked on pairs of
residues rather than on all point and shift words. At the exact
conductor q, the table condition has two indices both below q. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

def matchAt (Z : Panel) (F G : PTm 2) (q a b e x : PTm n) :=
  le (self Z q a b x+inst2 G b x) (cross Z q a b x+inst2 F b x+e)

def matchesAt (Z : Panel) (F G : PTm 2) (q a e x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶
    matchAt Z F G (Syn.shift q) (Syn.shift a) (var 0) (Syn.shift e) (Syn.shift x))

def tableFit (Z : Panel) (F G : PTm 2) (q e x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶
    matchesAt Z F G (Syn.shift q) (var 0) (Syn.shift e) (Syn.shift x))

ipra_subst matchAt [subst_self,subst_cross]
ipra_subst matchesAt [subst_matchAt,Syn.subst_shift,Syn.shift_subst]
ipra_subst tableFit [subst_matchesAt,Syn.subst_shift,Syn.shift_subst]

theorem fit_cell (A : System) (Z : Panel) (F G : PTm 2) (i h e x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (m : Γ ⊢[PRAAx] tableFit Z F G (inst1 A.q x) e x) :
    Γ ⊢[PRAAx] le (inst2 (positive (add A.q A.d) (A.samples Z)) i (pairT h x)+
      inst2 (A.lookup G) i (pairT h x)) (inst2 (negative (add A.q A.d) (A.samples Z)) i
        (pairT h x)+inst2 (A.lookup F) i (pairT h x)+e) := by
  have p := Common.pos_of_two_le hq
  have ha : Γ ⊢[PRAAx] lt (A.argument i x) (inst1 A.q x) := (div_mod_at p).andE₂
  have hb : Γ ⊢[PRAAx] lt (A.increment h i x) (inst1 A.q x) := (div_mod_at p).andE₂
  have a : Γ ⊢[PRAAx] matchesAt Z F G (inst1 A.q x) (A.argument i x) e x := by
    ipra_elim m at (A.argument i x) with [ha] using [tableFit,subst_matchesAt]
  have b : Γ ⊢[PRAAx] matchAt Z F G (inst1 A.q x) (A.argument i x) (A.increment h i x) e x := by
    ipra_elim a at (A.increment h i x) with [hb] using [matchesAt,subst_matchAt]
  exact le_congr (congrAdd (A.positive_at Z i h x hq) (A.lookup_eq G h i x)).eqSymm
    (congrAdd (congrAdd (A.negative_at Z i h x hq) (A.lookup_eq F h i x)) (.eqRefl e)).eqSymm b

theorem fit_of_table (A : System) (Z : Panel) (F G : PTm 2) (e x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (m : Γ ⊢[PRAAx] tableFit Z F G (inst1 A.q x) e x) :
    Γ ⊢[PRAAx] A.pointwiseFit (A.samples Z) F G x e := by
  unfold pointwiseFit
  ipra_enter [_hh] with [hq,m] using [subst_fit,subst_tableFit,subst_size,subst_inst1]
  unfold fit
  ipra_enter [_hi] with [hq,m] using [subst_tableFit,subst_inst1]
  exact A.fit_cell Z F G _ _ _ _ hq m

#print axioms fit_of_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
