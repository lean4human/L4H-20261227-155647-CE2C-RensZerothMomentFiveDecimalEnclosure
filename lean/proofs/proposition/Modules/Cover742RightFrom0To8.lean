import ScaleInterval
import Grid742Right0To8
namespace RensLocation.Cover742RightFrom0To8

lemma step0 : covers (72529490000000000000/100000000000000000000) (12055773657/10000000000) (12059122482/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12055773657) (b:=12059122482)
    (l:=72529420555556944445) (r:=72529405901205278940) (P:=72529490000000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right0.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right1.upper) (by decide)

lemma step1 : covers (72529490000000000000/100000000000000000000) (12059122482/10000000000) (12062808770/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12059122482) (b:=12062808770)
    (l:=72529405901205278940) (r:=72529388149285471568) (P:=72529490000000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right1.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right2.upper) (by decide)

lemma step2 : covers (72529490000000000000/100000000000000000000) (12062808770/10000000000) (12066866743/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12062808770) (b:=12066866743)
    (l:=72529388149285471568) (r:=72529366643330927278) (P:=72529490000000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right2.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right3.upper) (by decide)

lemma step3 : covers (72529490000000000000/100000000000000000000) (12066866743/10000000000) (12071334140/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12066866743) (b:=12071334140)
    (l:=72529366643330927278) (r:=72529340587172309884) (P:=72529490000000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right3.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right4.upper) (by decide)

lemma step4 : covers (72529490000000000000/100000000000000000000) (12071334140/10000000000) (12076252586/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12071334140) (b:=12076252586)
    (l:=72529340587172309884) (r:=72529309015028652710) (P:=72529490000000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right4.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right5.upper) (by decide)

lemma step5 : covers (72529490000000000000/100000000000000000000) (12076252586/10000000000) (12081668006/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12076252586) (b:=12081668006)
    (l:=72529309015028652710) (r:=72529270755105306680) (P:=72529490000000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right5.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right6.upper) (by decide)

lemma step6 : covers (72529490000000000000/100000000000000000000) (12081668006/10000000000) (12087631082/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12081668006) (b:=12087631082)
    (l:=72529270755105306680) (r:=72529224385316961590) (P:=72529490000000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right6.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right7.upper) (by decide)

lemma step7 : covers (72529490000000000000/100000000000000000000) (12087631082/10000000000) (12094197763/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12087631082) (b:=12094197763)
    (l:=72529224385316961590) (r:=72529168179371760080) (P:=72529490000000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right7.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node742Right8.upper) (by decide)

theorem covered : covers (72529490000000000000/100000000000000000000) (12055773657/10000000000) (12094197763/10000000000) :=
  (glue (glue (glue step0 step1) (glue step2 step3)) (glue (glue step4 step5) (glue step6 step7)))
end RensLocation.Cover742RightFrom0To8
