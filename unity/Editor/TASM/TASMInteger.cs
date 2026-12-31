using System;
using System.Globalization;

namespace jp.ootr.TASM.Editor
{
    // The integer and enum literals of the typed heap.
    internal static class TASMInteger
    {
        // The value a literal has in the integer type `type`, boxed as that type.
        internal static object Parse(Type type, string value)
        {
            var culture = CultureInfo.InvariantCulture;
            const NumberStyles style = NumberStyles.AllowLeadingSign;
            object result;
            switch (Type.GetTypeCode(type))
            {
                case TypeCode.Byte: result = byte.Parse(value, style, culture); break;
                case TypeCode.SByte: result = sbyte.Parse(value, style, culture); break;
                case TypeCode.Int16: result = short.Parse(value, style, culture); break;
                case TypeCode.UInt16: result = ushort.Parse(value, style, culture); break;
                case TypeCode.Int32: result = int.Parse(value, style, culture); break;
                case TypeCode.UInt32: result = uint.Parse(value, style, culture); break;
                case TypeCode.Int64: result = long.Parse(value, style, culture); break;
                case TypeCode.UInt64: result = ulong.Parse(value, style, culture); break;
                default: throw new FormatException("Unsupported TASM integer type: " + type);
            }
            if (Convert.ToString(result, culture) != value) throw new FormatException("Noncanonical TASM integer.");
            return result;
        }

        // The value of `enumType` a literal names. Why not one integer type for every enum: `Enum.IsDefined`
        // takes the enum's own underlying type only, and a wider number would wrap into a member of a narrower enum.
        internal static object ParseEnum(Type enumType, string value, bool admitsUnnamed)
        {
            var number = Parse(Enum.GetUnderlyingType(enumType), value);
            if (!admitsUnnamed && !Enum.IsDefined(enumType, number))
                throw new FormatException("Invalid TASM " + enumType + ".");
            return Enum.ToObject(enumType, number);
        }
    }
}
