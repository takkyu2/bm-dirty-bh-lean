module

public import DirtyBH.ThermalMoment

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.FacePin

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res Mobility
variable {A X Y : Mat I} {v : I → ℝ} {d : I → I → ℕ}

def parity (i : I) := lower i * (lower i)ᵀ - (lower i)ᵀ * lower i
def fromSite (J : I → I → ℝ) (i : I) := ∑ j, J i j • lower j

theorem parity_symm (i : I) : (parity i)ᵀ = parity i := by
  simp [parity]

theorem parity_left (i : I) : parity i * lower i = lower i := by
  have h := congrArg (fun A : Mat I => A * lower i) (anticom i)
  simp only [add_mul,mul_assoc,lower_sq,mul_zero,add_zero,one_mul] at h
  rw [parity,sub_mul,mul_assoc,h,mul_assoc,lower_sq,mul_zero,sub_zero]

theorem parity_right (i : I) : lower i * parity i = -lower i := by
  have h := parity_left i
  unfold parity at h ⊢
  rw [sub_mul,mul_assoc _ (lower i),lower_sq,mul_zero,sub_zero,mul_assoc] at h
  rw [mul_sub,← mul_assoc,lower_sq,zero_mul,h,zero_sub]

theorem parity_upper_left (i : I) : parity i * (lower i)ᵀ = -(lower i)ᵀ := by
  simpa only [transpose_mul,parity_symm,transpose_neg] using
    congrArg Matrix.transpose (parity_right i)

theorem parity_upper_right (i : I) : (lower i)ᵀ * parity i = (lower i)ᵀ := by
  simpa only [transpose_mul,parity_symm] using congrArg Matrix.transpose (parity_left i)

theorem parity_sq (i : I) : parity i * parity i = 1 := by
  conv_lhs => rhs; rw [parity]
  rw [mul_sub,← mul_assoc,parity_left,← mul_assoc,parity_upper_left,neg_mul,sub_neg_eq_add,anticom]

theorem from_comm (h : ∀ x, J x x = 0) (i : I) (b : Bool) :
    Commute (fromSite J i) (bit i b) := by
  unfold fromSite
  refine Commute.sum_left _ _ _ fun j _ => ?_
  by_cases hi : j = i
  · subst j; simp [h]
  · show _ * _ = _ * _
    rw [smul_mul_assoc,mul_smul_comm]
    exact congrArg (fun A : Mat I => J i j • A) (bit_comm hi false b).eq

theorem from_upper (h : ∀ x, J x x = 0) (i : I) :
    fromSite J i * (lower i)ᵀ = (lower i)ᵀ * fromSite J i := by
  rw [upper_eq]; exact (from_comm h _ true).eq

theorem from_parity (h : ∀ x, J x x = 0) (i : I) :
    fromSite J i * parity i = parity i * fromSite J i := by
  have hc : Commute (fromSite J i) (lower i) := from_comm h i false
  have hd : Commute (fromSite J i) (lower i)ᵀ := from_upper h _
  exact ((hc.mul_right hd).sub_right (hd.mul_right hc)).eq

theorem speed_hop (i j k : I) :
    speed (hop j k) (lower i) = if j = i then parity i * lower k else 0 := by
  have hc : lower k * lower i = lower i * lower k := by
    by_cases h : k = i
    · rw [h]
    exact (bit_comm h false false).eq
  rw [speed,hop,mul_assoc _ (lower k),hc,← mul_assoc,← mul_assoc,← sub_mul]
  by_cases h : j = i
  · subst j; rw [ite_eq_left rfl]; rfl
  · have he : lower i * (lower j)ᵀ = (lower j)ᵀ * lower i := by
      rw [upper_eq]; exact (bit_comm (Ne.symm h) false true).eq
    rw [ite_eq_right h,he,sub_self,zero_mul]

theorem speed_site (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (i : I) :
    speed (ham v μ J) (lower i) = (v i-μ) • lower i - parity i * fromSite J i := by
  have h : diagonal (diagE v μ) = ∑ j, (v j-μ) • hop j j := by
    ext m n
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hop,occupied,diagonal_apply]
    by_cases he : m = n <;> simp [he,diagE]
  have hs (f : I → Mat I) : speed (∑ j, f j) (lower i) = ∑ j, speed (f j) (lower i) := by
    simp only [speed,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  have ha (a : ℝ) (A : Mat I) : speed (a • A) (lower i) = a • speed A (lower i) := by
    rw [speed,mul_smul_comm,smul_mul_assoc,← smul_sub]; rfl
  have hh (A D : Mat I) : speed (A-D) (lower i) = speed A (lower i) - speed D (lower i) := by
    simp only [speed,sub_mul,mul_sub]; abel
  rw [ham,h,hh]
  simp only [hs,ha,speed_hop,smul_ite,smul_zero,Finset.sum_ite_eq',mem_univ,
    ↓reduceIte,parity_left,fromSite,Finset.mul_sum,mul_smul_comm]
  rw [sum_comm]
  simp

theorem double_site (v : I → ℝ) (μ : ℝ) (h : ∀ x, J x x = 0) (i : I) :
    let C := speed (ham v μ J) (lower i)
    C*(lower i)ᵀ-(lower i)ᵀ*C =
      (v i-μ) • parity i + (2:ℝ) • ((lower i)ᵀ * fromSite J i) := by
  dsimp only
  rw [speed_site,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    mul_assoc (parity i),from_upper h,← mul_assoc (parity i),parity_upper_left,
    ← mul_assoc (lower i)ᵀ,parity_upper_right,neg_mul]
  rw [show (2:ℝ)=1+1 by norm_num,add_smul,one_smul]
  unfold parity
  rw [smul_sub]
  abel

theorem second_site (v : I → ℝ) (μ : ℝ) (h : ∀ x, J x x = 0) (i : I) :
    let C := speed (ham v μ J) (lower i)
    let Y := fromSite J i
    C*Cᵀ+Cᵀ*C = (v i-μ)^2 • (1 : Mat I) + (Y*Yᵀ+Yᵀ*Y) := by
  let Y := fromSite J i
  let Z := parity i
  let X := lower i
  have hz : Z*Z = 1 := parity_sq _
  have hs : Zᵀ = Z := parity_symm _
  have hzy : Y*Z = Z*Y := from_parity h _
  have hy : Y*Xᵀ = Xᵀ*Y := from_upper h _
  have hy' : X*Yᵀ = Yᵀ*X := by
    simpa only [transpose_mul,transpose_transpose] using congrArg Matrix.transpose hy
  have hw : Z*Y * (Z*Y)ᵀ = Y*Yᵀ := by
    rw [← hzy,transpose_mul,hs,Matrix.mul_assoc,← Matrix.mul_assoc Z,hz,one_mul]
  have hw' : (Z*Y)ᵀ * (Z*Y) = Yᵀ*Y := by
    rw [transpose_mul,hs,Matrix.mul_assoc,← Matrix.mul_assoc Z,hz,one_mul]
  have he : X * (Z*Y)ᵀ = -((Z*Y)ᵀ*X) := by
    rw [transpose_mul,hs,← mul_assoc,hy',mul_assoc,mul_assoc]
    change Yᵀ * (lower i * parity i) = -(Yᵀ * (parity i * lower i))
    rw [parity_right,parity_left,mul_neg]
  have he' : Z*Y * Xᵀ = -(Xᵀ * (Z*Y)) := by
    simpa only [transpose_mul,transpose_transpose,transpose_neg] using congrArg Matrix.transpose he
  have hu : X * Xᵀ + Xᵀ * X = 1 := anticom i
  dsimp only
  rw [speed_site]
  change ((v i-μ) • X-Z*Y) * ((v i-μ) • X-Z*Y)ᵀ +
    ((v i-μ) • X-Z*Y)ᵀ * ((v i-μ) • X-Z*Y) = _ + (Y*Yᵀ+Yᵀ*Y)
  rw [transpose_sub,transpose_smul,sub_mul,sub_mul,mul_sub,mul_sub,mul_sub,mul_sub,
    hw,hw',← hu,sq,mul_smul,smul_add,smul_add]
  simp only [smul_mul_assoc,mul_smul_comm,he,he',smul_neg]
  abel

end DirtyBH.FacePin
