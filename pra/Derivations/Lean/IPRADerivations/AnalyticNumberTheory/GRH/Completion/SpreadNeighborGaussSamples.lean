import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussTable

/-! The quadratic samples and the affine responses can be supplied
by tables on the same q residues. After a translation by h the
second sample is read at the first argument plus the actual
polarized difference, reduced modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

def argument (A : System) (i x : PTm n) :=
  rem (phase A.T A.V (inst1 A.q x) (inst1 A.d x) (inst1 A.f x) (inst1 A.r x)
    i (inst1 A.z x)) (inst1 A.q x)

def increment (A : System) (h i x : PTm n) := rem (A.offset h i x) (inst1 A.q x)

def read (A : System) (F : PTm 2) : PTm 2 := inst2 F (A.argument (var 0) (var 1)) (var 1)

def samples (A : System) (Z : Panel) : Panel := ⟨A.read Z.P,A.read Z.M,A.read Z.R,A.read Z.S⟩

ipra_subst argument [subst_phase]
ipra_subst increment [subst_offset]

theorem read_at (A : System) (F : PTm 2) (i x : PTm n) :
    inst2 (A.read F) i x = inst2 F (A.argument i x) x := by
  change Syn.subst ![i,x] (A.read F) = _
  simp only [read,subst_argument,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem lookup_eq (A : System) (F : PTm 2) (h i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (A.lookup F) i (pairT h x) ≐ inst2 F (A.increment h i x) x :=
  (A.lookup_at F h i x).eqTrans (congrInst2 F
    (congrAp2 remF (A.intercept_at h i x) (.eqRefl _)) (.eqRefl _))

theorem forward (A : System) (i h x : PTm n) (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) :
    Γ ⊢[PRAAx] A.argument (inst2 (add A.q A.d) h (pairT i x)) x ≐
      rem (A.argument i x + A.increment h i x) (inst1 A.q x) := by
  have p := Common.pos_of_two_le hq
  ipra_rw [add_at] using [subst_argument]
  exact (first_difference A.T A.V _ _ _ _ _ _ _ hq).eqTrans
    (rem_add_congr p (rem_rem' _ p).eqSymm (rem_rem' _ p).eqSymm)

def pairValue (F G : PTm 2) (q a b x : PTm n) := inst2 F a x*inst2 G (rem (a+b) q) x

ipra_subst pairValue

theorem pair_at (A : System) (F G : PTm 2) (i h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) :
    Γ ⊢[PRAAx] inst2 (colB (product (add A.q A.d) (A.read F) (A.read G))) i (pairT h x) ≐
      pairValue F G (inst1 A.q x) (A.argument i x) (A.increment h i x) x := by
  refine (at_shift _ _ _ _ _ _).eqTrans ?_
  rw [read_at,read_at]
  exact congrMul (.eqRefl _) (congrInst2 G (A.forward _ _ _ hq) (.eqRefl _))

def self (Z : Panel) (q a b x : PTm n) :=
  (pairValue Z.P Z.P q a b x+pairValue Z.M Z.M q a b x)+
    (pairValue Z.R Z.R q a b x+pairValue Z.S Z.S q a b x)

def cross (Z : Panel) (q a b x : PTm n) :=
  (pairValue Z.P Z.M q a b x+pairValue Z.M Z.P q a b x)+
    (pairValue Z.R Z.S q a b x+pairValue Z.S Z.R q a b x)

ipra_subst self [subst_pairValue]
ipra_subst cross [subst_pairValue]

theorem positive_at (A : System) (Z : Panel) (i h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) :
    Γ ⊢[PRAAx] inst2 (positive (add A.q A.d) (A.samples Z)) i (pairT h x) ≐
      self Z (inst1 A.q x) (A.argument i x) (A.increment h i x) x := by
  let p := fun X Y => colB (product (add A.q A.d) (A.read X) (A.read Y))
  change Γ ⊢[PRAAx] inst2 (addBody (addBody (p Z.P Z.P) (p Z.M Z.M))
    (addBody (p Z.R Z.R) (p Z.S Z.S))) i (pairT h x) ≐ _
  rw [inst2_addBody,inst2_addBody,inst2_addBody]
  exact congrAdd (congrAdd (A.pair_at Z.P Z.P i h x hq) (A.pair_at Z.M Z.M i h x hq))
    (congrAdd (A.pair_at Z.R Z.R i h x hq) (A.pair_at Z.S Z.S i h x hq))

theorem negative_at (A : System) (Z : Panel) (i h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) :
    Γ ⊢[PRAAx] inst2 (negative (add A.q A.d) (A.samples Z)) i (pairT h x) ≐
      cross Z (inst1 A.q x) (A.argument i x) (A.increment h i x) x := by
  let p := fun X Y => colB (product (add A.q A.d) (A.read X) (A.read Y))
  change Γ ⊢[PRAAx] inst2 (addBody (addBody (p Z.P Z.M) (p Z.M Z.P))
    (addBody (p Z.R Z.S) (p Z.S Z.R))) i (pairT h x) ≐ _
  rw [inst2_addBody,inst2_addBody,inst2_addBody]
  exact congrAdd (congrAdd (A.pair_at Z.P Z.M i h x hq) (A.pair_at Z.M Z.P i h x hq))
    (congrAdd (A.pair_at Z.R Z.S i h x hq) (A.pair_at Z.S Z.R i h x hq))

#print axioms positive_at
#print axioms negative_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
