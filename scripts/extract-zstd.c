/* Stream the official Lean toolchain into tar on an existing GCC image. */
#include <stdio.h>
#include <zstd.h>

int main(void) {
    static unsigned char input[131072];
    static unsigned char output[131072];
    ZSTD_DStream *stream = ZSTD_createDStream();
    if (stream == NULL || ZSTD_isError(ZSTD_initDStream(stream))) {
        return 1;
    }
    size_t remaining = 1;
    size_t size;
    while ((size = fread(input, 1, sizeof(input), stdin)) != 0) {
        ZSTD_inBuffer in = {input, size, 0};
        while (in.pos < in.size) {
            ZSTD_outBuffer out = {output, sizeof(output), 0};
            remaining = ZSTD_decompressStream(stream, &out, &in);
            if (ZSTD_isError(remaining) || fwrite(output, 1, out.pos, stdout) != out.pos) {
                return 1;
            }
        }
    }
    ZSTD_freeDStream(stream);
    return remaining != 0 || ferror(stdin) || fflush(stdout) != 0;
}
