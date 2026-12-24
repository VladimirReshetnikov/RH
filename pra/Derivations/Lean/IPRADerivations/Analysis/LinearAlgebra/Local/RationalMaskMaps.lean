import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskedRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowCutoff

/-! # Programs converting a selected row to a cell and back

Keep the class address while changing the word grid. Replace
the address by its rank only when encoding a cell. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank sel)
open FilteredEnumerationCode (subst_sel)

def project (u : ClassMask) (v t : PTm 1) : PTm 2 :=
  let up (s : PTm 1) := inst1 s (var 1)
  let a := indexClass (up u.E) (up u.e) (up u.d) (up u.D) (up v) (var 0)
  let k := indexWord (up u.E) (up u.e) (up u.d) (up u.D) (up v) (var 0)
  rank u.keep a (var 1) * up (wordLimit u.e u.d u.D t) +
    resizeWord (up u.E) (up u.e) (up u.d) (up u.D) (classBasis (up u.d) (up u.D) a) (up v) (up t) k

def restore (u : ClassMask) (v t : PTm 1) : PTm 2 :=
  let up (s : PTm 1) := inst1 s (var 1)
  let W := up (wordLimit u.e u.d u.D t)
  let a := sel u.keep (quo (var 0) W) (up (classLimit u.d u.D)) (var 1)
  let k := resizeWord (up u.E) (up u.e) (up u.d) (up u.D) (classBasis (up u.d) (up u.D) a)
    (up t) (up v) (rem (var 0) W)
  rowIndex (up u.E) (up u.e) (up u.d) (up u.D) (up v) a k

theorem project_at (u : ClassMask) (v t r : PTm 1) :
    inst2 (u.project v t) r (var 0) =
      u.position (indexClass u.E u.e u.d u.D v r) * wordLimit u.e u.d u.D t +
        resizeWord u.E u.e u.d u.D (classBasis u.d u.D (indexClass u.E u.e u.d u.D v r))
          v t (indexWord u.E u.e u.d u.D v r) := by
  simp only [project,inst2,subst_resizeWord,subst_classBasis,subst_indexClass,subst_indexWord,
    PTm.subst_add,PTm.subst_mul,rank,subst_ap2,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]
  rfl

theorem restore_at (u : ClassMask) (v t z : PTm 1) :
    inst2 (u.restore v t) z (var 0) =
      let a := u.address (quo z (wordLimit u.e u.d u.D t))
      rowIndex u.E u.e u.d u.D v a
        (resizeWord u.E u.e u.d u.D (classBasis u.d u.D a) t v (rem z (wordLimit u.e u.d u.D t))) := by
  simp only [restore,inst2,subst_rowIndex,subst_resizeWord,subst_classBasis,subst_sel,quo,rem,
    subst_ap2,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]
  rfl

#print axioms project_at
#print axioms restore_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
