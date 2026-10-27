; ModuleID = 'logical_record_example.d671588b6d294cc0-cgu.0'
source_filename = "logical_record_example.d671588b6d294cc0-cgu.0"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx11.0.0"

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable
define noundef i32 @automatch_entry(ptr noundef captures(none) %logical, i32 noundef %arg0) unnamed_addr #0 personality ptr @rust_eh_personality {
bb1:
  %_12.sroa.0.0.copyload = load i32, ptr %logical, align 1
  %_6 = getelementptr inbounds nuw i8, ptr %logical, i64 4
  %_14.sroa.0.0.copyload = load i8, ptr %_6, align 1
  %_3.i = add i32 %_12.sroa.0.0.copyload, %arg0
  %0 = xor i8 %_14.sroa.0.0.copyload, 3
  store i32 %_3.i, ptr %logical, align 1
  store i8 %0, ptr %_6, align 1
  ret i32 %_3.i
}

; Function Attrs: nounwind uwtable
declare noundef range(i32 0, 10) i32 @rust_eh_personality(i32 noundef, i32 noundef, i64 noundef, ptr noundef, ptr noundef) unnamed_addr #1

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable "frame-pointer"="non-leaf" "probe-stack"="inline-asm" "target-cpu"="apple-m1" }
attributes #1 = { nounwind uwtable "frame-pointer"="non-leaf" "probe-stack"="inline-asm" "target-cpu"="apple-m1" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"uwtable", i32 2}
!2 = !{i32 7, !"frame-pointer", i32 1}
!3 = !{!"rustc version 1.98.1 (48a229cea 2026-09-01)"}
