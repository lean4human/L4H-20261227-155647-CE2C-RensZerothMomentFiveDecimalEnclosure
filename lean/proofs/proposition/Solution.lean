import Target
import FinalBound
import Cover742LeftFrom0To24
import Cover742LeftFrom24To44
import Cover742LeftFrom44To64
import Cover742LeftFrom64To84
import Cover742LeftFrom84To102
import Cover742LeftFrom102To112
import Cover742LeftFrom112To121
import Cover742RightFrom0To8
import Cover742RightFrom8To18
import Cover742RightFrom18To38
import Cover742RightFrom38To58
import Cover742RightFrom58To78
import Cover742RightFrom78To98
import Cover742RightFrom98To118
import Cover742RightFrom118To132

open RensLocation

theorem wishpool_solution : wishpool_target_prop := by
  apply fromGrid
  have h := (glue (glue (glue Cover742LeftFrom0To24.covered (glue Cover742LeftFrom24To44.covered Cover742LeftFrom44To64.covered)) (glue (glue Cover742LeftFrom64To84.covered Cover742LeftFrom84To102.covered) (glue Cover742LeftFrom102To112.covered Cover742LeftFrom112To121.covered))) (glue (glue (glue Cover742RightFrom0To8.covered Cover742RightFrom8To18.covered) (glue Cover742RightFrom18To38.covered Cover742RightFrom38To58.covered)) (glue (glue Cover742RightFrom58To78.covered Cover742RightFrom78To98.covered) (glue Cover742RightFrom98To118.covered Cover742RightFrom118To132.covered))))
  norm_num at h
  exact h
